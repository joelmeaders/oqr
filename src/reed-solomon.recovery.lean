import «reed-solomon.forney»

namespace QR.ReedSolomon

open Polynomial
open QR.GF256 (Element point)

noncomputable section

private def differenceTerms (received original : List Element) : List (Element × Element) :=
  blockTerms (List.zipWith (· - ·) received original)

def symbolErrors (received original : List Element) : List (Element × Element) :=
  (differenceTerms received original).filter fun x => decide (x.2 ≠ 0)

def blockSyndromes (block : List Element) : Nat → QRPolynomial
  | 0 => 0
  | n + 1 => blockSyndromes block n + monomial n (syndrome n block)

theorem block_syndromes_coeff (block : List Element) (n k : Nat) :
    (blockSyndromes block n).coeff k = if k < n then syndrome k block else 0 := by
  induction n with
  | zero => simp [blockSyndromes]
  | succ n ih =>
    rw [blockSyndromes, coeff_add, ih, coeff_monomial]
    by_cases h : k < n
    · simp [h, show n ≠ k by omega, show k < n + 1 by omega]
    by_cases e : k = n
    · subst k; simp
    · simp [h, Ne.symm e, show ¬k < n + 1 by omega]

theorem correctable_syndrome_polynomial (received original : List Element) (parity : Nat)
    (size : received.length = original.length) (codeword : ∀ k < parity, syndrome k original = 0) :
    blockSyndromes received parity = errorSyndromes parity (symbolErrors received original) := by
  ext k
  rw [block_syndromes_coeff]
  by_cases hk : k < parity
  · rw [error_syndromes_coeff _ _ _ hk]
    simp only [hk, ite_true, symbolErrors, moment_filter, differenceTerms, moment_difference k _ _ size,
      ← syndrome_eq_moment, codeword k hk, sub_zero]
  · simp only [hk, ite_false, error_syndromes_high (symbolErrors received original) parity k (by omega)]

private theorem equal_points (terms : List (Element × Element))
    (distinct : terms.Pairwise (fun a b => a.1 ≠ b.1))
    (x y : Element × Element) (hx : x ∈ terms) (hy : y ∈ terms) (h : x.1 = y.1) : x = y := by
  induction terms with
  | nil => simp at hx
  | cons z tail ih =>
    rw [List.pairwise_cons] at distinct
    rcases List.mem_cons.mp hx with hx | hx
    · subst x
      rcases List.mem_cons.mp hy with rfl | hy
      · rfl
      · exact False.elim (distinct.1 y hy h)
    · rcases List.mem_cons.mp hy with hy | hy
      · subst y
        exact False.elim (distinct.1 x hx h.symm)
      · exact ih distinct.2 hx hy

def probe (locator evaluator : QRPolynomial) (location : Element) : Option (Option Element) :=
  let inverse := location⁻¹
  if locator.eval inverse ≠ 0 then some none
  else
    let denominator := (derivative locator).eval inverse
    if denominator = 0 then none
    else some (some (location * evaluator.eval inverse / denominator))

private def edit (e : Element) : Option Element := if e = 0 then none else some e

/-- The duplicated power table supplies the inverse used by the root-search loop. -/
theorem root_index_inverse (i : Nat) (hi : i < 255) : point (255 - i) = (point i)⁻¹ := by
  have hp : point i ≠ 0 := fun h =>
    QR.GF256.power_ne_zero ⟨i, hi⟩ (congrArg Element.byte h)
  apply mul_left_cancel₀ hp
  rw [mul_inv_cancel₀ hp]
  change QR.GF256.Element.mk (QR.GF256.mul (QR.GF256.power i) (QR.GF256.power (255 - i))) = _
  rw [← QR.GF256.power_add, show i + (255 - i) = 255 by omega, QR.GF256.cycle]
  rfl

private theorem probe_matches_difference (differences : List (Element × Element))
    (points : ∀ x ∈ differences, x.1 ≠ 0)
    (distinct : differences.Pairwise (fun a b => a.1 ≠ b.1))
    (x : Element × Element) (hx : x ∈ differences) :
    let errors := differences.filter fun t => decide (t.2 ≠ 0)
    probe (errorLocator errors) (errorEvaluator errors) x.1 = some (edit x.2) := by
  let errors := differences.filter fun t => decide (t.2 ≠ 0)
  change probe (errorLocator errors) (errorEvaluator errors) x.1 = some (edit x.2)
  have nonzero := points x hx
  by_cases h : x.2 = 0
  · have notRoot : (errorLocator errors).eval x.1⁻¹ ≠ 0 := by
      intro hz
      obtain ⟨y, hm, hy⟩ := (error_locator_roots errors x.1⁻¹).mp hz
      have hm' : y ∈ differences ∧ y.2 ≠ 0 := by simpa [errors] using hm
      have hp : y.1 = x.1 :=
        mul_right_cancel₀ (inv_ne_zero nonzero) (hy.trans (mul_inv_cancel₀ nonzero).symm)
      have same := equal_points differences distinct y x hm'.1 hx hp
      exact hm'.2 (by simpa [same] using h)
    simp [probe, edit, h, notRoot]
  · have hm : x ∈ errors := by simp [errors, hx, h]
    have root := (error_locator_roots errors x.1⁻¹).mpr ⟨x, hm, mul_inv_cancel₀ nonzero⟩
    have value := forney_at_error errors x.1 x.2 nonzero (by simpa using hm)
      (distinct.sublist (List.filter_sublist ..))
    have isRoot : ¬(errorLocator errors).eval x.1⁻¹ ≠ 0 := fun h => h root
    simp only [probe, edit, h, isRoot, value.1, value.2, ite_false]

/-- Root scan, in position order. Once the budget is used, remaining symbols
are left alone. Failure propagates if the derivative vanishes at a root. -/
def scan (locator evaluator : QRPolynomial) (budget : Nat) :
    List Element → Option (List (Option Element))
  | [] => some []
  | x :: xs =>
    if budget = 0 then some (List.replicate (xs.length + 1) none)
    else do
      let value ← probe locator evaluator x
      let tail ← scan locator evaluator (budget - value.isSome.toNat) xs
      pure (value :: tail)

private theorem scan_matches (locator evaluator : QRPolynomial) (budget : Nat)
    (terms : List (Element × Element))
    (fits : (terms.filter fun x => decide (x.2 ≠ 0)).length ≤ budget)
    (probes : ∀ x ∈ terms, probe locator evaluator x.1 = some (edit x.2)) :
    scan locator evaluator budget (terms.map Prod.fst) =
      some (terms.map fun x => edit x.2) := by
  induction terms generalizing budget with
  | nil => rfl
  | cons x tail ih =>
    have tailProbes := fun y hy => probes y (List.mem_cons_of_mem _ hy)
    by_cases hz : x.2 = 0
    · have fitTail : (tail.filter fun x => decide (x.2 ≠ 0)).length ≤ budget := by
        simpa [hz] using fits
      have tailResult := ih budget fitTail tailProbes
      by_cases hb : budget = 0
      · have tailZero : List.replicate tail.length none = tail.map (fun x => edit x.2) := by
          cases tail with
          | nil => rfl
          | cons y ys =>
            simpa only [scan, hb, ite_true, List.map_cons, List.length_cons, List.length_map,
              Option.some.injEq] using tailResult
        simp only [scan, hb, ite_true, List.map_cons, List.length_map, List.replicate_succ, edit, hz, tailZero]
      · simp [scan, hb, probes x (by simp), edit, hz, tailResult]
    · have fitSucc : (tail.filter fun x => decide (x.2 ≠ 0)).length + 1 ≤ budget := by
        simpa [hz] using fits
      have hb : budget ≠ 0 := by omega
      have tailResult := ih (budget - 1) (by omega) tailProbes
      simp [scan, hb, probes x (by simp), edit, hz, tailResult]

def descendingPositions : Nat → List Element
  | 0 => []
  | n + 1 => point n :: descendingPositions n

private theorem block_positions (block : List Element) :
    (blockTerms block).map Prod.fst = descendingPositions block.length := by
  induction block <;> simp_all [blockTerms, descendingPositions]

private theorem edits_restore (received original : List Element)
    (size : received.length = original.length) :
    List.zipWith (fun byte e => byte + e.getD 0) received
      ((differenceTerms received original).map fun x => edit x.2) = original := by
  induction received generalizing original with
  | nil => cases original <;> simp_all
  | cons a tail ih =>
    cases original with
    | nil => simp at size
    | cons b rest =>
      have h : tail.length = rest.length := by simpa using size
      have value : (edit (a - b)).getD 0 = a - b := by by_cases h : a - b = 0 <;> simp [edit, h]
      have correction : a + (a - b) = b := calc
        a + (a - b) = a + -(a - b) := rfl
        _ = b := by rw [neg_sub, add_comm, sub_add_cancel]
      change (a + (edit (a - b)).getD 0) ::
        List.zipWith (fun byte e => byte + e.getD 0) tail ((differenceTerms tail rest).map fun x => edit x.2)
        = b :: rest
      rw [value, correction, ih rest h]

private theorem count_edits (terms : List (Element × Element)) :
    (terms.map fun x => edit x.2).countP Option.isSome =
      (terms.filter fun x => decide (x.2 ≠ 0)).length := by
  induction terms with
  | nil => rfl
  | cons x tail ih =>
    simp [edit] at ih
    by_cases h : x.2 = 0 <;> simp [edit, h, ih]

/-- Mathematical execution of the QR repair loops. The input list is in
transmission order. Root search visits its positions in reverse order. -/
def repairModel (received : List Element) (parity : Nat) : Option (List Element) :=
  let s := blockSyndromes received parity
  if s = 0 then some received
  else
    match locatorLimited s parity parity with
    | none => none
    | some state =>
      let evaluator := lowCoefficients (state.current * s) state.span
      match scan state.current evaluator state.span (descendingPositions received.length).reverse with
      | none => none
      | some edits =>
        if edits.countP Option.isSome ≠ state.span then none
        else
          let repaired := List.zipWith (fun byte e => byte + e.getD 0) received edits.reverse
          if blockSyndromes repaired parity = 0 then some repaired else none

theorem repair_model_recovers (received original : List Element) (parity : Nat)
    (sameLength : received.length = original.length) (size : received.length ≤ 255)
    (codeword : ∀ k < parity, syndrome k original = 0)
    (radius : (symbolErrors received original).length ≤ parity / 2) :
    repairModel received parity = some original := by
  let errors := symbolErrors received original
  let differences := differenceTerms received original
  have fits : 2 * errors.length ≤ parity := by change errors.length ≤ parity / 2 at radius; omega
  have errBounds : errors.length ≤ parity := by omega
  let s := blockSyndromes received parity
  have modelS : s = errorSyndromes parity errors :=
    correctable_syndrome_polynomial received original parity sameLength codeword
  have originalClean : blockSyndromes original parity = 0 := by
    ext k
    rw [block_syndromes_coeff, coeff_zero]
    by_cases h : k < parity <;> simp [h, codeword]
  by_cases clean : s = 0
  · have same : received = original := qr_accepted_unique received original sameLength size parity
      errBounds (by
        intro k hk
        have hz := congrArg (fun q : QRPolynomial => q.coeff k) clean
        simp [s, block_syndromes_coeff, hk, codeword k hk] at hz ⊢
        exact hz)
    simp only [repairModel, same, originalClean, ite_true]
  have diffSize : (List.zipWith (· - ·) received original).length = received.length := by simp [sameLength]
  have distinct : differences.Pairwise (fun a b => a.1 ≠ b.1) :=
    qr_points_distinct (List.zipWith (· - ·) received original) (by omega)
  have points (x) (hx : x ∈ differences) : x.1 ≠ 0 := by
    obtain ⟨i, hi, hp⟩ := terms_position _ x hx
    rw [hp]
    intro hz
    exact QR.GF256.power_ne_zero ⟨i, by omega⟩ (congrArg Element.byte hz)
  have errValid (x) (hx : x ∈ errors) : x.1 ≠ 0 ∧ x.2 ≠ 0 := by
    have hm : x ∈ differences ∧ x.2 ≠ 0 := by simpa [errors, differences, symbolErrors] using hx
    exact ⟨points _ hm.1, hm.2⟩
  have errDistinct : errors.Pairwise (fun a b => a.1 ≠ b.1) :=
    distinct.sublist (List.filter_sublist ..)
  let state := locatorModel s parity
  have found : state.span = errors.length ∧ state.current = errorLocator errors := by
    simpa only [← modelS] using locator_recovers_errors errors parity fits errValid errDistinct
  have evalExact :
      lowCoefficients (state.current * s) state.span = errorEvaluator errors := by
    rw [found.1, found.2, modelS, forney_evaluator_exact errors parity errBounds]
  have locationOrder : differences.map Prod.fst = descendingPositions received.length := by
    simp only [differences, differenceTerms, block_positions, diffSize]
  have allEdits := scan_matches (errorLocator errors) (errorEvaluator errors) errors.length
    differences.reverse (by simp [List.filter_reverse, errors, differences, symbolErrors]) (by
      intro x hx
      exact probe_matches_difference differences points distinct x (List.mem_reverse.mp hx))
  have candidates : scan state.current (lowCoefficients (state.current * s) state.span) state.span
      (descendingPositions received.length).reverse =
      some ((differences.map fun x => edit x.2).reverse) := by
    rw [evalExact, found.1, found.2]
    simpa only [List.map_reverse, locationOrder] using allEdits
  have count : ((differences.map fun x => edit x.2).reverse).countP Option.isSome = state.span := by
    rw [found.1, List.countP_eq_length_filter, List.filter_reverse, List.length_reverse,
      ← List.countP_eq_length_filter]
    exact count_edits differences
  have hasLocator : locatorLimited s parity parity = some state := by
    apply locator_never_rejects s (errorLocator errors) parity parity errors.length (le_refl _) fits
    rw [modelS]
    exact true_locator_connection errors parity
  change (if s = 0 then some received else
    match locatorLimited s parity parity with
    | none => none
    | some state =>
      match scan state.current (lowCoefficients (state.current * s) state.span) state.span
         (descendingPositions received.length).reverse with
      | none => none
      | some edits =>
        if edits.countP Option.isSome ≠ state.span then none else
          let repaired := List.zipWith (fun byte e => byte + e.getD 0) received edits.reverse
          if blockSyndromes repaired parity = 0 then some repaired else none) = some original
  have countMatches : ¬((differences.map fun x => edit x.2).reverse.countP Option.isSome ≠ state.span) :=
    fun h => h count
  have restored :
      List.zipWith (fun byte e => byte + e.getD 0) received (differences.map fun x => edit x.2) =
        original :=
    edits_restore received original sameLength
  simp only [clean, ite_false, hasLocator, candidates, countMatches, List.reverse_reverse,
    restored, originalClean, ite_true]

end
end QR.ReedSolomon
