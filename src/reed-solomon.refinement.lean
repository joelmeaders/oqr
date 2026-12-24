import «reed-solomon.program»
import «reed-solomon.recovery»

namespace QR.ReedSolomon.Refinement

open Polynomial
open QR.GF256 (Element point)
open Program

noncomputable section

@[simp] private theorem native_bind {α β : Type} (name : String) (x : α) (f : α → β) :
    native.bind name x f = f x := rfl

@[simp] private theorem native_branch {α : Type} (condition : Bool) (yes no : α) :
    native.branch condition yes no = (if condition then yes else no) := rfl

@[simp] private theorem native_le (a b : Nat) : native.le a b = decide (a ≤ b) := rfl
@[simp] private theorem native_natEq (a b : Nat) : native.natEq a b = decide (a = b) := rfl
@[simp] private theorem native_isZero (a : Element) : native.isZero a = decide (a = 0) := rfl
@[simp] private theorem native_size (a : Bytes) : native.size a = a.length := rfl
@[simp] private theorem native_plus (a b : Nat) : native.plus a b = a + b := rfl
@[simp] private theorem native_minus (a b : Nat) : native.minus a b = a - b := rfl
@[simp] private theorem native_divide (a b : Element) : native.divide a b = a / b := rfl
@[simp] private theorem native_multiply (a b : Element) : native.multiply a b = a * b := rfl
@[simp] private theorem native_power (i : Nat) : native.power i = point i := rfl
@[simp] private theorem native_natural (i : Nat) : native.natural i = i := rfl
@[simp] private theorem native_zeros (a : Bytes) :
    native.zeros a = a.all (fun byte => decide (byte = 0)) := rfl
@[simp] private theorem native_editsCount (a : Edits) :
    native.editsCount a = a.countP Option.isSome := rfl
private theorem native_badDerivative : native.badDerivative = Probe.badDerivative := rfl
private theorem native_missing : native.missing = Probe.missing := rfl
@[simp] private theorem native_correction (a : Element) : native.correction a = Probe.correction a := rfl
@[simp] private theorem native_some {α : Type} (x : α) : native.some x = some x := rfl
@[simp] private theorem native_none {α : Type} : (@native.none α) = none := rfl
@[simp] private theorem native_optional {α β : Type} (hint : String)
    (x : Option α) (none : β) (some : α → β) : native.optional hint x none some = x.elim none some := rfl

private def coefficients (p : QRPolynomial) (n : Nat) : Bytes := Program.bytes n p.coeff

@[simp] private theorem bytes_length (n : Nat) (f : Nat → Element) :
    (Program.bytes n f).length = n := by simp [Program.bytes]

@[simp] private theorem prefix_length (p : QRPolynomial) (n : Nat) :
    (coefficients p n).length = n := by simp [coefficients]

private theorem get_bytes (n : Nat) (f : Nat → Element) (i : Nat) (hi : i < n) :
    Program.get (Program.bytes n f) i = f i := by
  simp [Program.get, Program.bytes, hi]

private theorem get_prefix (p : QRPolynomial) (n i : Nat) (hi : i < n) :
    Program.get (coefficients p n) i = p.coeff i := get_bytes n p.coeff i hi

private theorem get_at (l : Bytes) (i : Nat) (hi : i < l.length) :
    Program.get l i = l[i] := by simp [Program.get, hi]

private theorem bytes_ext (n : Nat) (f g : Nat → Element)
    (h : ∀ i < n, f i = g i) : Program.bytes n f = Program.bytes n g := by
  unfold Program.bytes
  apply List.map_congr_left
  intro i hi
  exact h i (List.mem_range.mp hi)

private theorem fold_add (n : Nat) (f : Nat → Element) (a : Element) :
    Program.fold n a (fun i value => value + f i) = a + ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [Program.fold]
  | succ n ih =>
    change (List.range (n + 1)).foldl (fun value i => value + f i) a = _
    rw [List.range_succ, List.foldl_append]
    change Program.fold n a (fun i value => value + f i) + f n = _
    rw [ih, Finset.sum_range_succ, add_assoc]

private theorem get_in_order (b : Bytes) :
    (List.range b.length).map (Program.get b) = b := by
  apply List.ext_getElem
  · simp
  · intro i hi _
    have h : i < b.length := by simpa using hi
    simp [get_at b _ h]

private theorem syndrome_refines (block : Bytes) (p : Nat) :
    Program.syndromeBytes Program.native block p = coefficients (blockSyndromes block p) p := by
  change Program.bytes p (fun k =>
    Program.fold block.length 0 (fun j value => value * point k + Program.get block j)) = _
  apply bytes_ext
  intro k hk
  simp only [block_syndromes_coeff, hk, ite_true, Program.fold, syndrome]
  calc
    _ = ((List.range block.length).map (Program.get block)).foldl
        (fun value byte => value * point k + byte) 0 := by rw [List.foldl_map]
    _ = _ := by rw [get_in_order block]

private def buffer (length : Nat) (state : LocatorState) : LocatorBuffer :=
  ⟨coefficients state.current (length + 1), coefficients state.previous (length + 1),
    state.span, state.previousSpan, state.shift, state.scale⟩

@[simp] private theorem buffer_scale (p : Nat) (st : LocatorState) :
    native.scale (buffer p st) = st.scale := rfl

private theorem degree_previous (s : QRPolynomial) (k : Nat) (st : LocatorState)
    (ok : LocatorInvariant s k st) : st.previousSpan ≤ k := by
  have := ok.offset
  have := ok.positive_shift
  omega

private theorem discrepancy_refines (s : QRPolynomial) (p n : Nat) (st : LocatorState)
    (hn : n < p) (ok : LocatorInvariant s n st) :
    Program.discrepancy Program.native (coefficients s p) n (buffer p st) = (st.current * s).coeff n := by
  change Program.fold st.span (Program.get (coefficients s p) n)
    (fun j value =>
      value + Program.get (coefficients st.current (p + 1)) (j + 1) * Program.get (coefficients s p) (n - (j + 1))) = _
  rw [fold_add, get_prefix _ _ _ hn, locator_discrepancy_loop s n st ok]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have h := Finset.mem_range.mp hj
  have := ok.span_le
  rw [get_prefix _ _ _ (by omega), get_prefix _ _ _ (by omega)]

private theorem shifted_refines (s : QRPolynomial) (p n : Nat) (st : LocatorState) (amount : Element)
    (hn : n < p) (ok : LocatorInvariant s n st) :
    Program.shiftedBytes Program.native (coefficients s p) (buffer p st) amount =
      coefficients (st.current - C amount * shifted st) (p + 1) := by
  change Program.bytes ((coefficients s p).length + 1)
    (fun i => Program.get (coefficients st.current (p + 1)) i + if decide (st.shift ≤ i) then
      if decide (i - st.shift ≤ st.previousSpan) then amount * Program.get (coefficients st.previous (p + 1)) (i - st.shift)
      else 0 else 0) = _
  rw [prefix_length]
  apply bytes_ext
  intro i hi
  rw [get_prefix _ _ _ hi, locator_update_loop st amount i]
  by_cases hs : st.shift ≤ i
  · by_cases h : i - st.shift ≤ st.previousSpan
    · have prev := degree_previous s n st ok
      simp [hs, h, get_prefix _ _ _ (by omega : i - st.shift < p + 1)]
    · have outside : st.previous.coeff (i - st.shift) = 0 :=
        coeff_eq_zero_of_natDegree_lt (ok.previous_degree.trans_lt (by omega))
      simp [hs, h, outside]
  · simp [hs]

private def limitStep (s : QRPolynomial) (p n : Nat) (st : LocatorState) : Option LocatorState :=
  let next := locatorStep s n st
  if (st.current * s).coeff n ≠ 0 ∧ 2 * st.span ≤ n ∧ 2 * next.span > p
  then none else some next

private theorem iteration_refines (s : QRPolynomial) (p n : Nat) (st : LocatorState)
    (hn : n < p) (ok : LocatorInvariant s n st) :
    Program.locatorIteration Program.native (coefficients s p) n (buffer p st) =
      (limitStep s p n st).map (buffer p) := by
  unfold Program.locatorIteration
  simp only [native_bind]
  rw [discrepancy_refines s p n st hn ok]
  simp only [native_divide, buffer_scale, shifted_refines s p n st _ hn ok]
  by_cases zero : (st.current * s).coeff n = 0
  · simp [native, limitStep, locatorStep, buffer, zero]
  by_cases grow : st.span + st.span ≤ n
  · by_cases cap : (n + 1 - st.span) + (n + 1 - st.span) ≤ p
    · simp [native, limitStep, locatorStep, buffer, two_mul, zero, grow, cap, Nat.not_lt.mpr cap]
    · simp [native, limitStep, locatorStep, buffer, two_mul, zero, grow, cap, Nat.lt_of_not_ge cap]
  · simp [native, limitStep, locatorStep, buffer, two_mul, zero, grow]

private theorem limited_state (s : QRPolynomial) (p n : Nat) (st : LocatorState)
    (h : locatorLimited s p n = some st) : st = locatorModel s n := by
  induction n generalizing st with
  | zero => simpa [locatorLimited, locatorModel] using h.symm
  | succ n ih =>
    cases hs : locatorLimited s p n with
    | none => simp [locatorLimited, hs] at h
    | some old =>
      simp only [locatorLimited, hs] at h
      split at h
      · contradiction
      · simp only [Option.some.injEq] at h
        rw [← h, ih old hs, locatorModel]

private theorem fold_succ_eq {α : Type} (n : Nat) (initial : α) (step : Nat → α → α) :
    Program.fold (n + 1) initial step = step n (Program.fold n initial step) := by
  simp [Program.fold, List.range_succ, List.foldl_append]

private theorem locator_state_refines (s : QRPolynomial) (p n : Nat) (hn : n ≤ p) :
    Program.locatorStateBytes Program.native (coefficients s p) n =
      (locatorLimited s p n).map (buffer p) := by
  induction n with
  | zero =>
    change some (LocatorBuffer.mk _ _ 0 0 1 1) = some (buffer p ({} : LocatorState))
    have oneBytes : Program.bytes (p + 1) (fun i => if i = 0 then (1 : Element) else 0) =
        coefficients 1 (p + 1) := by
      apply bytes_ext
      intro i _
      by_cases h : i = 0 <;> simp [coeff_one, h]
    simp [native, buffer, prefix_length, oneBytes]
  | succ n ih =>
    have stepEq : Program.locatorStateBytes Program.native (coefficients s p) (n + 1) =
      (Program.locatorStateBytes Program.native (coefficients s p) n).bind
        (Program.locatorIteration Program.native (coefficients s p) n) := by
      simp only [Program.locatorStateBytes, native, fold_succ_eq]
      cases Program.fold n _ _ <;> rfl
    rw [stepEq, ih (by omega)]
    cases h : locatorLimited s p n with
    | none => simp [locatorLimited, h]
    | some st =>
      have good : LocatorInvariant s n st := by
        rw [limited_state s p n st h]
        exact locator_invariant s n
      simpa [locatorLimited, h, limitStep] using iteration_refines s p n st (by omega) good

private theorem locator_refines (s : QRPolynomial) (p : Nat) :
    Program.locatorBytes Program.native (coefficients s p) =
      (locatorLimited s p p).map (fun st => coefficients st.current (st.span + 1)) := by
  unfold Program.locatorBytes
  simp only [native_size, prefix_length]
  rw [locator_state_refines s p p (le_refl _)]
  cases h : locatorLimited s p p with
  | none => rfl
  | some st =>
    have good : LocatorInvariant s p st := by
      rw [limited_state s p p st h]
      exact locator_invariant s p
    change some (Program.bytes (st.span + 1) (Program.get (coefficients st.current (p + 1)))) =
      some (coefficients st.current (st.span + 1))
    congr 1
    apply bytes_ext
    intro i hi
    have := good.span_le
    exact get_prefix _ _ _ (by omega)

private theorem reverse_indices (n : Nat) :
    (List.range n).map (fun i => n - i - 1) = (List.range n).reverse := by
  apply List.ext_getElem
  · simp
  · intro i hi _
    simp [List.getElem_reverse]
    omega

private theorem horner_refines (p : QRPolynomial) (n : Nat) (atPoint : Element)
    (above : ∀ i, n ≤ i → p.coeff i = 0) :
    Program.horner Program.native (coefficients p n) atPoint = p.eval atPoint := by
  change Program.fold (coefficients p n).length 0 (fun i value =>
    value * atPoint + Program.get (coefficients p n) ((coefficients p n).length - i - 1)) = _
  rw [prefix_length]
  calc
    _ = (((List.range n).map fun i => n - i - 1).map (Program.get (coefficients p n))).foldl
        (fun value byte => value * atPoint + byte) 0 := by
      simp [Program.fold, List.foldl_map]
    _ = (((List.range n).reverse).map p.coeff).foldl
        (fun value byte => value * atPoint + byte) 0 := by
      rw [reverse_indices]
      congr 1
      apply List.map_congr_left
      intro i hi
      exact get_prefix _ _ _ (List.mem_range.mp (by simpa using hi))
    _ = _ := by rw [List.foldl_map]; exact evaluate_occupied_buffer p n atPoint above

private theorem evaluator_refines (s c : QRPolynomial) (p span : Nat) (bound : span ≤ p) :
    Program.evaluatorBytes Program.native (coefficients s p) (coefficients c (span + 1)) span =
      coefficients (lowCoefficients (c * s) span) span := by
  change Program.bytes span (fun i => Program.fold (i + 1) 0 fun j v =>
    v + Program.get (coefficients s p) (i - j) * Program.get (coefficients c (span + 1)) j) = _
  apply bytes_ext
  intro i hi
  rw [fold_add, zero_add, forney_evaluator_loop s c span i hi]
  apply Finset.sum_congr rfl
  intro j hj
  have h := Finset.mem_range.mp hj
  rw [get_prefix _ _ _ (by omega), get_prefix _ _ _ (by omega)]

private theorem derivative_refines (c : QRPolynomial) (span : Nat) :
    Program.derivativeBytes Program.native (coefficients c (span + 1)) span =
      coefficients (Polynomial.derivative c) span := by
  change Program.bytes span (fun i => if decide (i % 2 = 0) then
    Program.get (coefficients c (span + 1)) (i + 1) else 0) = _
  apply bytes_ext
  intro i hi
  rw [forney_derivative_coeff, get_prefix _ _ _ (by omega)]
  simp

private def probeOption : Probe → Option (Option Element)
  | .missing => some none
  | .badDerivative => none
  | .correction byte => some (some byte)

private theorem probe_refines (c w : QRPolynomial) (span i : Nat) (hi : i < 255)
    (degree : c.natDegree ≤ span) (numerator : ∀ j, span ≤ j → w.coeff j = 0) :
    probeOption (Program.probeAt Program.native
      (coefficients c (span + 1)) (coefficients w span) (coefficients (Polynomial.derivative c) span) i) =
      QR.ReedSolomon.probe c w (point i) := by
  have atC : Program.horner Program.native (coefficients c (span + 1)) (point (255 - i)) =
      c.eval (point i)⁻¹ := by
    rw [horner_refines _ _ _ (fun j hj => coeff_eq_zero_of_natDegree_lt (by omega)),
      root_index_inverse _ hi]
  have atD : Program.horner Program.native (coefficients (Polynomial.derivative c) span) (point (255 - i)) =
      (Polynomial.derivative c).eval (point i)⁻¹ := by
    rw [horner_refines _ _ _ (fun j hj => by
      rw [forney_derivative_coeff, coeff_eq_zero_of_natDegree_lt (by omega : c.natDegree < j + 1)]
      simp), root_index_inverse _ hi]
  have atW : Program.horner Program.native (coefficients w span) (point (255 - i)) =
      w.eval (point i)⁻¹ := by
    rw [horner_refines _ _ _ numerator, root_index_inverse _ hi]
  unfold Program.probeAt
  simp only [native_bind, native_minus, native_natural, native_power, native_branch,
    native_isZero, native_divide, native_multiply, native_correction]
  rw [atC]
  by_cases h : c.eval (point i)⁻¹ = 0
  · simp only [h, decide_true, ite_true]
    rw [atD]
    by_cases k : (Polynomial.derivative c).eval (point i)⁻¹ = 0
    · simp [QR.ReedSolomon.probe, probeOption, h, k, native_badDerivative]
    · simp [QR.ReedSolomon.probe, probeOption, h, k, atW]
  · simp [QR.ReedSolomon.probe, probeOption, h, native_missing]

private theorem scan_list_refines (q : Nat → Probe) (c w : QRPolynomial) (budget : Nat)
    (positions : List Nat) (h : ∀ i ∈ positions, probeOption (q i) = QR.ReedSolomon.probe c w (point i)) :
    Program.scanList q budget positions = QR.ReedSolomon.scan c w budget (positions.map point) := by
  induction positions generalizing budget with
  | nil => rfl
  | cons i rest ih =>
    have head := (h i (by simp)).symm
    have tail : ∀ j ∈ rest, probeOption (q j) = QR.ReedSolomon.probe c w (point j) :=
      fun j hj => h j (List.mem_cons_of_mem _ hj)
    by_cases zero : budget = 0
    · simp [Program.scanList, QR.ReedSolomon.scan, zero]
    · cases hi : q i <;>
        simp [Program.scanList, QR.ReedSolomon.scan, zero, hi, head, probeOption, ih _ tail,
          Option.map_eq_bind]

private theorem scan_filled (q : Nat → Probe) (budget n : Nat) (before : Edits) :
    Program.scanWrites q budget (before ++ List.replicate n none) (List.range' before.length n) =
      (Program.scanList q budget (List.range' before.length n)).map (before ++ ·) := by
  induction n generalizing budget before with
  | zero => simp [Program.scanWrites, Program.scanList]
  | succ n ih =>
    rw [List.range'_succ]
    by_cases stop : budget = 0
    · simp [Program.scanWrites, Program.scanList, stop]
    cases hit : q before.length with
    | badDerivative => simp [Program.scanWrites, Program.scanList, stop, hit]
    | missing =>
      simp only [Program.scanWrites, Program.scanList, stop, ite_false, hit]
      have h := ih budget (before ++ [none])
      simpa [List.append_assoc, List.replicate_succ, Option.map_map, Function.comp_def] using h
    | correction value =>
      simp only [Program.scanWrites, Program.scanList, stop, ite_false, hit,
        List.replicate_succ, List.set_append_right _ _ (le_refl _), Nat.sub_self, List.set_cons_zero]
      have h := ih (budget - 1) (before ++ [some value])
      simpa [List.append_assoc, Option.map_map, Function.comp_def] using h

theorem scan_primitive_refines (q : Nat → Probe) (n budget : Nat) :
    Program.native.scan n budget q = Program.scanList q budget (List.range n) := by
  change Program.scanWrites q budget (List.replicate n none) (List.range n) = _
  rw [List.range_eq_range']
  simpa using scan_filled q budget n []

private theorem ascending_positions (n : Nat) :
    (List.range n).map point = (descendingPositions n).reverse := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [List.range_succ, List.map_append, ih, descendingPositions, List.reverse_cons]

private theorem scan_refines (c w : QRPolynomial) (n span : Nat) (size : n ≤ 255)
    (degree : c.natDegree ≤ span) (numerator : ∀ i, span ≤ i → w.coeff i = 0) :
    Program.native.scan n span (Program.probeAt Program.native
      (coefficients c (span + 1)) (coefficients w span) (coefficients (Polynomial.derivative c) span)) =
      QR.ReedSolomon.scan c w span (descendingPositions n).reverse := by
  rw [scan_primitive_refines, scan_list_refines, ascending_positions]
  intro i hi
  exact probe_refines c w span i ((List.mem_range.mp hi).trans_le size) degree numerator

private theorem scan_length (q : Nat → Probe) (positions : List Nat) (budget : Nat) (edits : Edits)
    (h : Program.scanList q budget positions = some edits) : edits.length = positions.length := by
  induction positions generalizing budget edits with
  | nil => simp [Program.scanList] at h; simp [← h]
  | cons i rest ih =>
    by_cases zero : budget = 0
    · simp [Program.scanList, zero] at h
      simp [← h]
    cases hi : q i with
    | badDerivative => simp [Program.scanList, zero, hi] at h
    | missing =>
      cases ht : Program.scanList q budget rest with
      | none => simp [Program.scanList, zero, hi, ht] at h
      | some tail =>
        simp [Program.scanList, zero, hi, ht] at h
        simp [← h, ih _ _ ht]
    | correction a =>
      cases ht : Program.scanList q (budget - 1) rest with
      | none => simp [Program.scanList, zero, hi, ht] at h
      | some tail =>
        simp [Program.scanList, zero, hi, ht] at h
        simp [← h, ih _ _ ht]

private theorem writes_refine (block : Bytes) (edits : Edits) (size : edits.length = block.length) :
    Program.applyEdits Program.native block edits =
      List.zipWith (fun byte e => byte + e.getD 0) block edits.reverse := by
  change Program.bytes block.length (fun i =>
    Program.get block i + (edits[block.length - i - 1]?.getD none).getD 0) = _
  apply List.ext_getElem
  · simp [size]
  · intro i hi _
    have h : i < block.length := by simpa using hi
    have he : block.length - 1 - i < edits.length := by omega
    simp [Program.bytes, get_at _ _ h, List.getElem_zipWith, List.getElem_reverse, size,
      show block.length - i - 1 = block.length - 1 - i by omega]
    rw [List.getElem?_eq_getElem he]
    rfl

private theorem clean_refines (block : Bytes) (p : Nat) :
    (coefficients (blockSyndromes block p) p).all (fun a => decide (a = 0)) = true ↔
      blockSyndromes block p = 0 := by
  constructor
  · intro h
    ext i
    rw [block_syndromes_coeff, coeff_zero]
    by_cases hi : i < p
    · have hm : (blockSyndromes block p).coeff i ∈ coefficients (blockSyndromes block p) p :=
        List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
      simpa [block_syndromes_coeff, hi] using List.all_eq_true.mp h _ hm
    · simp [hi]
  · intro h
    apply List.all_eq_true.mpr
    intro a ha
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    simp [h]

private def modelCorrection (block : Bytes) (p : Nat) (c w : QRPolynomial) (span : Nat) : Option Bytes :=
  match QR.ReedSolomon.scan c w span (descendingPositions block.length).reverse with
  | none => none
  | some edits =>
    if edits.countP Option.isSome ≠ span then none
    else
      let repaired := List.zipWith (fun byte e => byte + e.getD 0) block edits.reverse
      if blockSyndromes repaired p = 0 then some repaired else none

private theorem correction_refines (block : Bytes) (s c : QRPolynomial) (p span : Nat)
    (size : block.length ≤ 255) (degree : c.natDegree ≤ span) (bounds : span ≤ p) :
    Program.correctFromLocator Program.native block (coefficients s p) (coefficients c (span + 1)) p =
      modelCorrection block p c (lowCoefficients (c * s) span) span := by
  let w := lowCoefficients (c * s) span
  have above (j : Nat) (hj : span ≤ j) : w.coeff j = 0 := by
    simp [w, coeff_low, Nat.not_lt.mpr hj]
  let q := Program.probeAt Program.native (coefficients c (span + 1))
    (coefficients w span) (coefficients (Polynomial.derivative c) span)
  have scanEq := scan_refines c w block.length span size degree above
  have evalEq := evaluator_refines s c p span bounds
  have derEq := derivative_refines c span
  unfold Program.correctFromLocator
  simp only [native_bind, native_size, prefix_length, native_minus, native_natural, Nat.add_sub_cancel,
    native_optional, native_none, native_some, native_branch, native_natEq, native_editsCount, native_zeros]
  rw [evalEq, derEq]
  change (Program.native.scan block.length span q).elim none _ = modelCorrection block p c w span
  rw [scanEq]
  cases h : QR.ReedSolomon.scan c w span (descendingPositions block.length).reverse with
  | none => simp [modelCorrection, h]
  | some edits =>
    have hl : edits.length = block.length := by
      have succScan : Program.scanList q span (List.range block.length) = some edits := by
        rw [← scan_primitive_refines]
        exact scanEq.trans h
      simpa using scan_length q (List.range block.length) span edits succScan
    have wr := writes_refine block edits hl
    let fixed := List.zipWith (fun byte e => byte + e.getD 0) block edits.reverse
    have synd := syndrome_refines fixed p
    have hl' : Program.applyEdits Program.native block edits = fixed := wr
    dsimp only [Option.elim]
    by_cases count : edits.countP Option.isSome = span
    · have zero := clean_refines fixed p
      simp only [modelCorrection, h, count, ite_true, decide_true, hl', synd]
      by_cases clean : blockSyndromes fixed p = 0
      · have yes := zero.mpr clean
        rw [yes]
        change some fixed = (if span ≠ span then none else
          if blockSyndromes fixed p = 0 then some fixed else none)
        simp [clean]
      · have no : (coefficients (blockSyndromes fixed p) p).all (fun a => decide (a = 0)) = false := by
          cases t : (coefficients (blockSyndromes fixed p) p).all (fun a => decide (a = 0))
          · rfl
          · exact False.elim (clean (zero.mp t))
        simp [no, clean, fixed]
    · simp [modelCorrection, h, count]

/-- The executable meaning of the generated repair program refines the
polynomial model on every QR-sized block, including when the model rejects. -/
theorem repair_refines (block : Bytes) (p : Nat) (size : block.length ≤ 255) :
    Program.repairedBytes Program.native block p = repairModel block p := by
  let s := blockSyndromes block p
  have syndromeBytes := syndrome_refines block p
  unfold Program.repairedBytes repairModel
  simp only [native_bind, native_optional, native_none, native_some, native_branch, native_zeros]
  rw [syndromeBytes]
  change (if (coefficients s p).all (fun a => decide (a = 0)) then some block else _) =
    (if s = 0 then some block else _)
  by_cases clean : s = 0
  · have yes := (clean_refines block p).mpr clean
    rw [yes]
    simp only [clean, ite_true]
  have no : (coefficients s p).all (fun a => decide (a = 0)) = false := by
    cases h : (coefficients s p).all (fun a => decide (a = 0))
    · rfl
    · exact False.elim (clean ((clean_refines block p).mp h))
  simp only [no, clean, Bool.false_eq_true, ite_false]
  rw [locator_refines]
  cases h : locatorLimited s p p with
  | none => rfl
  | some st =>
    have good : LocatorInvariant s p st := by
      rw [limited_state s p p st h]
      exact locator_invariant s p
    exact correction_refines block s st.current p st.span size good.connection.degree good.span_le

theorem shipped_corrects (received original : Bytes) (p : Nat)
    (sameLength : received.length = original.length) (size : received.length ≤ 255)
    (codeword : ∀ k < p, syndrome k original = 0)
    (radius : (symbolErrors received original).length ≤ p / 2) :
    Program.repairedBytes Program.native received p = some original := by
  rw [repair_refines received p size]
  exact repair_model_recovers received original p sameLength size codeword radius

/-- Return value and observable buffer of the generated in-place entry point.
The TypeScript commits the successful result with one typed-array copy. -/
def repairEffect (input : Bytes) (parity : Nat) : Bool × Bytes :=
  match Program.repairedBytes Program.native input parity with
  | none => (false, input)
  | some out => (true, out)

theorem repair_effect_refines (input : Bytes) (p : Nat) (size : input.length ≤ 255) :
    repairEffect input p =
      match repairModel input p with
      | none => (false, input)
      | some out => (true, out) := by
  rw [repairEffect, repair_refines input p size]
  rfl

private theorem corrected_length (block s locator : Bytes) (parity : Nat) (out : Bytes)
    (success : Program.correctFromLocator Program.native block s locator parity = some out) :
    out.length = block.length := by
  simp only [Program.correctFromLocator, native_bind, native_optional, native_some, native_none,
    native_branch, Option.elim] at success
  split at success
  · dsimp only at success
    split at success
    · split at success
      · rw [Option.some.inj success.symm]
        exact bytes_length _ _
      · contradiction
    · contradiction
  · contradiction

theorem repair_result_length (input out : Bytes) (p : Nat)
    (success : Program.repairedBytes Program.native input p = some out) :
    out.length = input.length := by
  simp only [Program.repairedBytes, native_bind, native_optional, native_some, native_none,
    native_branch, Option.elim] at success
  split at success
  · rw [Option.some.inj success]
  · split at success
    · exact corrected_length _ _ _ _ _ success
    · contradiction

end
end QR.ReedSolomon.Refinement
