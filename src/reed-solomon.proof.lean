import LemmaScript
import «qr-field»

namespace QR.ReedSolomon

variable {F : Type*} [Field F]

/-- The syndrome contribution of a list of (field point, symbol difference) pairs. -/
def moment (k : ℕ) : List (F × F) → F
  | [] => 0
  | (point, difference) :: tail => difference * point ^ k + moment k tail

private def scale (center : F) (xs : List (F × F)) : List (F × F) :=
  xs.map fun (p, a) => (p, a * (p - center))

private theorem moment_scale (center : F) (k : ℕ) (xs : List (F × F)) :
    moment k (scale center xs) = moment (k + 1) xs - center * moment k xs := by
  induction xs with
  | nil => simp [moment, scale]
  | cons x xs ih =>
    rcases x with ⟨p, a⟩
    change a * (p - center) * p ^ k + moment k (scale center xs) =
      a * p ^ (k + 1) + moment (k + 1) xs - center * (a * p ^ k + moment k xs)
    rw [ih, pow_succ, mul_add, add_sub_add_comm]
    simp only [mul_sub, sub_mul]
    congr 2 <;> ac_rfl

private theorem zero_moments (xs : List (F × F)) (h : ∀ x ∈ xs, x.2 = 0) :
    ∀ k, moment k xs = 0 := by
  intro k
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨p, a⟩
    have ha : a = 0 := h (p, a) (by simp)
    rw [moment, ha, zero_mul, zero_add]
    exact ih fun y hy => h y (List.mem_cons_of_mem _ hy)

/-- Distinct field points with zero moments through the support size have zero
symbol differences. For QR, the points are distinct powers of the field generator. -/
theorem eq_zero_of_syndromes (n : ℕ) (xs : List (F × F)) (length : xs.length = n)
    (distinct : xs.Pairwise fun x y => x.1 ≠ y.1)
    (syndromes : ∀ k < n, moment k xs = 0) : ∀ x ∈ xs, x.2 = 0 := by
  induction n generalizing xs with
  | zero => simp [List.length_eq_zero_iff.mp length]
  | succ n ih =>
    cases xs with
    | nil => simp at length
    | cons x xs =>
      rcases x with ⟨p, a⟩
      have hn : xs.length = n := by simpa using length
      rw [List.pairwise_cons] at distinct
      have scaled := ih (scale p xs) (by simpa [scale] using hn)
        (by simpa [scale, List.pairwise_map] using distinct.2) (by
          intro k hk
          have h₀ := syndromes k (by omega)
          have h₁ := syndromes (k + 1) (by omega)
          rw [moment_scale]
          change a * p ^ k + moment k xs = 0 at h₀
          change a * p ^ (k + 1) + moment (k + 1) xs = 0 at h₁
          rw [eq_neg_of_add_eq_zero_right h₀, eq_neg_of_add_eq_zero_right h₁]
          simp [pow_succ, mul_left_comm, mul_comm])
      have tailZero : ∀ y ∈ xs, y.2 = 0 := by
        intro y hy
        have hs : y.2 * (y.1 - p) = 0 := scaled _ (List.mem_map.mpr ⟨y, hy, rfl⟩)
        exact (mul_eq_zero.mp hs).resolve_right (sub_ne_zero.mpr (Ne.symm (distinct.1 y hy)))
      have head := syndromes 0 (by omega)
      change a * p ^ 0 + moment 0 xs = 0 at head
      rw [pow_zero, mul_one, zero_moments xs tailZero, add_zero] at head
      intro y hy
      rcases List.mem_cons.mp hy with hy | hy
      · simpa [hy] using head
      · exact tailZero y hy

/-- Two candidates within the radius can differ on at most twice the radius.
If that support has zero syndrome difference, their symbols agree. -/
theorem corrections_agree (radius parity : ℕ) (xs : List (F × F))
    (support : xs.length ≤ 2 * radius) (budget : 2 * radius ≤ parity)
    (distinct : xs.Pairwise fun x y => x.1 ≠ y.1)
    (same : ∀ k < parity, moment k xs = 0) : ∀ x ∈ xs, x.2 = 0 :=
  eq_zero_of_syndromes xs.length xs rfl distinct
    (fun k hk => same k (lt_of_lt_of_le hk (support.trans budget)))

open QR.GF256 (Element point point_pow)

/-- QR sends the highest-degree coefficient first. -/
def blockTerms : List Element → List (Element × Element)
  | [] => []
  | byte :: tail => (point tail.length, byte) :: blockTerms tail

/-- The syndrome loop in reed-solomon.ts, using the concrete QR field. -/
def syndrome (k : Nat) (block : List Element) : Element :=
  block.foldl (fun value byte => value * point k + byte) 0

private theorem horner_eq_moment (k : Nat) (block : List Element) (initial : Element) :
    block.foldl (fun value byte => value * point k + byte) initial =
      initial * point k ^ block.length + moment k (blockTerms block) := by
  induction block generalizing initial with
  | nil => simp [blockTerms, moment]
  | cons byte tail ih =>
    simp only [List.foldl_cons, ih, List.length_cons, pow_succ', ← mul_assoc, add_mul,
      blockTerms, moment]
    rw [point_pow k tail.length, point_pow tail.length k, Nat.mul_comm k tail.length, add_assoc]

theorem syndrome_eq_moment (k : Nat) (block : List Element) :
    syndrome k block = moment k (blockTerms block) := by
  simp [syndrome, horner_eq_moment]

theorem terms_position (block : List Element) (x : Element × Element)
    (hx : x ∈ blockTerms block) : ∃ i < block.length, x.1 = point i := by
  induction block with
  | nil => simp [blockTerms] at hx
  | cons a tail ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨tail.length, by simp, rfl⟩
    · obtain ⟨i, hi, hp⟩ := ih hx
      exact ⟨i, by simpa using hi.le, hp⟩

theorem qr_points_distinct (block : List Element) (size : block.length ≤ 255) :
    (blockTerms block).Pairwise (fun x y => x.1 ≠ y.1) := by
  induction block with
  | nil => simp [blockTerms]
  | cons a tail ih =>
    rw [blockTerms, List.pairwise_cons]
    have tailSize : tail.length < 255 := by simpa using size
    refine ⟨?_, ih (by omega)⟩
    intro x hx h
    obtain ⟨i, hi, hp⟩ := terms_position tail x hx
    have he : QR.GF256.power tail.length = QR.GF256.power i :=
      congrArg Element.byte (h.trans hp)
    have eq := QR.GF256.points_injective
      (a₁ := ⟨tail.length, tailSize⟩) (a₂ := ⟨i, hi.trans tailSize⟩) he
    exact (ne_of_gt hi) (congrArg Fin.val eq)

theorem moment_difference (k : Nat) (left right : List Element)
    (size : left.length = right.length) :
    moment k (blockTerms (List.zipWith (· - ·) left right)) =
      moment k (blockTerms left) - moment k (blockTerms right) := by
  induction left generalizing right with
  | nil =>
    cases right <;> simp_all [blockTerms, moment]
  | cons a left ih =>
    cases right with
    | nil => simp at size
    | cons b right =>
      have h : left.length = right.length := by simpa using size
      simp only [List.zipWith_cons_cons, blockTerms, moment, List.length_zipWith,
        ← h, min_self, ih right h, sub_mul, add_sub_add_comm]

theorem moment_filter (k : Nat) (terms : List (Element × Element)) :
    moment k (terms.filter (fun t => decide (t.2 ≠ 0))) = moment k terms := by
  induction terms with
  | nil => rfl
  | cons a tail ih =>
    simp at ih
    by_cases h : a.2 = 0 <;> simp [h, moment, ih]

private theorem equal_of_zero_difference (left right : List Element)
    (size : left.length = right.length)
    (zero : ∀ t ∈ blockTerms (List.zipWith (· - ·) left right), t.2 = 0) :
    left = right := by
  induction left generalizing right with
  | nil => exact (List.length_eq_zero_iff.mp size.symm).symm
  | cons a left ih =>
    cases right with
    | nil => simp at size
    | cons b right =>
      have head : a - b = 0 :=
        zero (point (List.zipWith (· - ·) left right).length, a - b) (by simp [blockTerms])
      have tail := ih right (by simpa using size) (by
        intro t ht
        exact zero t (by simp [blockTerms, ht]))
      simp [sub_eq_zero.mp head, tail]

/-- The concrete QR syndrome check distinguishes any two blocks whose
differences fit in the parity budget. Both blocks are in transmission order. -/
theorem qr_accepted_unique (left right : List Element) (sameLength : left.length = right.length)
    (size : left.length ≤ 255) (parity : Nat)
    (support : ((blockTerms (List.zipWith (· - ·) left right)).filter
      (fun t => decide (t.2 ≠ 0))).length ≤ parity)
    (same : ∀ k < parity, syndrome k left = syndrome k right) :
    left = right := by
  let difference := List.zipWith (· - ·) left right
  let terms := (blockTerms difference).filter (fun t => decide (t.2 ≠ 0))
  have distinct := (qr_points_distinct difference (by simpa [difference, sameLength] using size))
  have vanish (k : Nat) (hk : k < terms.length) : moment k terms = 0 := by
    have equal := same k (hk.trans_le support)
    rw [syndrome_eq_moment, syndrome_eq_moment] at equal
    simp only [terms, moment_filter, difference, moment_difference k left right sameLength, equal, sub_self]
  have allZero := eq_zero_of_syndromes terms.length terms rfl
    (distinct.sublist (List.filter_sublist ..)) vanish
  refine equal_of_zero_difference left right sameLength ?_
  intro t ht
  by_contra hn
  exact hn (allZero t (by simp [terms, difference, ht, hn]))

end QR.ReedSolomon
