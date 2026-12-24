import «layout.def»

set_option velvet.semantics.termination "total"

prove_correct masked by
  velvet_vcgen [masked] with expose_names
  all_goals
    intro h
    simp [Pure.masked, h, Int.add_comm]
  case ensures_6 =>
    simp only [Int.tmod_eq_emod_of_nonneg (Int.mul_nonneg require_1 require_3)]
    omega

-- Mask 4 in the QR specification uses the parity of the two integer quotients.
theorem mask_four (x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Pure.masked x y 4 ↔ (y / 2 + x / 3) % 2 = 0 := by
  simp [Pure.masked, Int.tmod_eq_emod_of_nonneg hx, Int.tmod_eq_emod_of_nonneg hy]
  omega

prove_correct interleavedIndex by
  velvet_vcgen [interleavedIndex] with finish [Pure.interleavedIndex]

-- Every transmitted byte belongs to exactly one (block, offset), including
-- when all blocks have the same length. After the common data columns the
-- order rotates by the number of short blocks.
theorem interleaving_bijective (n short data parity : ℤ)
    (hn : 0 < n) (hs : 1 ≤ short) (hsn : short ≤ n)
    (_hd : 0 ≤ data) (hp : 0 ≤ parity) :
    Set.BijOn (fun p : ℤ × ℤ => Pure.interleavedIndex p.1 p.2 n short data)
      {p | 0 ≤ p.1 ∧ p.1 < n ∧ 0 ≤ p.2 ∧
        p.2 < data + parity + (if p.1 < short then 0 else 1)}
      (Set.Ico 0 ((data + parity) * n + (n - short))) := by
  let undo := fun k : ℤ =>
    let i := k / n
    let r := k % n
    (if i < data then r else if r + short < n then r + short else r + short - n, i)
  have roundTrip (b i : ℤ) (hb : 0 ≤ b) (hbn : b < n) (hi : 0 ≤ i)
      (hsize : i < data + parity + (if b < short then 0 else 1)) :
      Pure.interleavedIndex b i n short data ∈ Set.Ico 0 ((data + parity) * n + (n - short)) ∧
      undo (Pure.interleavedIndex b i n short data) = (b, i) := by
    let r := if i < data then b else if b < short then b + n - short else b - short
    have hr : 0 ≤ r ∧ r < n := by unfold r; split_ifs <;> omega
    have hpos : Pure.interleavedIndex b i n short data = r + n * i := by
      unfold Pure.interleavedIndex r
      split_ifs <;> grind
    rw [hpos]
    constructor
    · change 0 ≤ _ ∧ _ < _
      have := Int.mul_nonneg hn.le hi
      by_cases h : i < data + parity
      · have h' := Int.mul_le_mul_of_nonneg_right (show i + 1 ≤ data + parity by omega) hn.le
        rw [Int.add_mul, one_mul, Int.mul_comm i n] at h'
        omega
      · have last : i = data + parity := by split_ifs at hsize <;> omega
        rw [← last, Int.mul_comm i n]
        unfold r
        split_ifs at * <;> omega
    · simp only [undo, Int.add_mul_ediv_left _ _ hn.ne', Int.ediv_eq_zero_of_lt hr.1 hr.2,
                 zero_add, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hr.1 hr.2]
      simp only [Prod.mk.injEq, and_true]
      unfold r
      split_ifs <;> omega
  refine ⟨fun p h => (roundTrip p.1 p.2 h.1 h.2.1 h.2.2.1 h.2.2.2).1, ?_, ?_⟩
  · rintro ⟨b, i⟩ ⟨hb, hn', hi, hsize⟩ ⟨c, j⟩ ⟨hc, hc', hj, hsize'⟩ heq
    exact (roundTrip b i hb hn' hi hsize).2.symm.trans
      ((congrArg undo heq).trans (roundTrip c j hc hc' hj hsize').2)
  · rintro k ⟨hlo, hhi⟩
    have hi := Int.ediv_nonneg hlo hn.le
    have hr := Int.emod_nonneg k hn.ne'
    have hrn := Int.emod_lt_of_pos k hn
    have hk := Int.emod_add_mul_ediv k n
    have hbound : k / n < data + parity + 1 := (Int.ediv_lt_iff_lt_mul hn).2 (by
      rw [Int.add_mul, one_mul]; omega)
    have last : k / n = data + parity → k % n < n - short := by
      intro h
      rw [h, Int.mul_comm] at hk
      omega
    refine ⟨undo k, ?_, ?_⟩
    · simp only [Set.mem_ofPred_eq, undo]
      split_ifs <;> omega
    · simp only [undo, Pure.interleavedIndex]
      rw [Int.mul_comm] at hk
      split_ifs <;> (try rw [Int.add_mul, one_mul]) <;> omega

-- The first even spacing to cover the span equals the rounded-up quotient.
private theorem regular_step (v n s : ℤ) (hn : 0 < n) (hs : 0 ≤ s) (even : s.tmod 2 = 0)
    (prev : (s - 2) * n < 4 * v + 4) (done : ¬s * n < 4 * v + 4) :
    s = 2 * Int.fdiv (2 * v + n + 1) n := by
  rw [Int.tmod_eq_emod_of_nonneg hs] at even
  have he : s = 2 * (s / 2) := by omega
  rw [he, Int.sub_mul, Int.mul_assoc] at prev
  rw [he, Int.mul_assoc] at done
  rw [Int.fdiv_eq_ediv_of_nonneg _ hn.le,
      (Int.ediv_eq_iff_of_pos hn).2 (show s / 2 * n ≤ 2 * v + n + 1 ∧
        2 * v + n + 1 < s / 2 * n + n by omega)]
  exact he

-- The initial gap can differ from the regular spacing. Check both for all versions.
private theorem center_spacing : ∀ j : Fin 41, 2 ≤ j.val →
    let v := j.val
    let n : ℤ := ↑(1 + v / 7)
    let s := if v = 32 then 26 else 2 * Int.fdiv (2 * ↑v + n + 1) n
    let first : ℤ := ↑(10 + 4 * v) - (n - 1) * s
    12 ≤ s ∧ s ≤ 28 ∧ 18 ≤ first ∧ first ≤ 34 := by
  decide +kernel

prove_correct alignmentCenters by
  velvet_vcgen [alignmentCenters] with (expose_names; try finish)
  case termination =>
    have := Int.mul_le_mul_of_nonneg_left (by omega : (1 : ℤ) ≤ ↑(1 + version / 7)) (by omega : 0 ≤ step)
    rw [Int.mul_one] at this
    grind
  case ensures_3 =>
    have hs := regular_step version _ step (by grind) (by omega) invariant_2 invariant_3 h_done_with
    intro k h hk
    rw [invariant_8 k h hk, hs]
    simp
    grind
  case ensures_4 =>
    have hs := regular_step version _ step (by grind) (by omega) invariant_2 invariant_3 h_done_with
    have hb := center_spacing ⟨version, by omega⟩ (by simp; omega)
    dsimp only at hb
    rw [← hs] at hb
    intro k h hk
    rw [invariant_8 k h hk]
    by_cases h₁ : k = 1
    · subst k
      rw [show (1 - 1 : ℤ).toNat = 0 from rfl, invariant_7]
      grind
    · rw [invariant_8 (k - 1) (by omega) (by omega),
          show (↑(1 + version / 7) : ℤ) - (k - 1) = ↑(1 + version / 7) - k + 1 by omega,
          add_mul, one_mul]
      grind
