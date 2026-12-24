import «qr-field»
import Mathlib.Algebra.Polynomial.Degree.Operations

namespace QR.ReedSolomon

open Polynomial
open QR.GF256 (Element)

noncomputable section

abbrev QRPolynomial := Polynomial Element

/-- The locator recurrence holds from its span through the last processed syndrome. -/
structure Connection (s c : QRPolynomial) (span processed : Nat) : Prop where
  constant : c.coeff 0 = 1
  degree : c.natDegree ≤ span
  vanishes : ∀ k, span ≤ k → k < processed → (c * s).coeff k = 0

structure LocatorState where
  current : QRPolynomial := 1
  previous : QRPolynomial := 1
  span : Nat := 0
  previousSpan : Nat := 0
  shift : Nat := 1
  scale : Element := 1

def shifted (state : LocatorState) : QRPolynomial := X ^ state.shift * state.previous

/-- Polynomial form of one iteration of the QR decoder's locator loop. The
snapshot retains its span as well as its coefficients. -/
def locatorStep (s : QRPolynomial) (n : Nat) (state : LocatorState) : LocatorState :=
  let discrepancy := (state.current * s).coeff n
  if discrepancy = 0 then { state with shift := state.shift + 1 }
  else
    let updated := state.current - C (discrepancy / state.scale) * shifted state
    if 2 * state.span ≤ n then
      ⟨updated, state.current, n + 1 - state.span, state.span, 1, discrepancy⟩
    else { state with current := updated, shift := state.shift + 1 }

def locatorModel (s : QRPolynomial) : Nat → LocatorState
  | 0 => {}
  | n + 1 => locatorStep s n (locatorModel s n)

def locatorLimited (s : QRPolynomial) (parity : Nat) : Nat → Option LocatorState
  | 0 => some {}
  | n + 1 =>
    match locatorLimited s parity n with
    | none => none
    | some state =>
      let next := locatorStep s n state
      if (state.current * s).coeff n ≠ 0 ∧ 2 * state.span ≤ n ∧ 2 * next.span > parity
      then none
      else some next

structure LocatorInvariant (s : QRPolynomial) (n : Nat) (state : LocatorState) : Prop where
  connection : Connection s state.current state.span n
  span_le : state.span ≤ n
  previous_degree : state.previous.natDegree ≤ state.previousSpan
  positive_shift : 0 < state.shift
  offset : state.previousSpan + state.shift = n + 1 - state.span
  nonzero_scale : state.scale ≠ 0
  previous_vanishes : ∀ k, state.previousSpan + state.shift ≤ k → k < n →
    (shifted state * s).coeff k = 0
  previous_discrepancy : state.previousSpan + state.shift ≤ n →
    (shifted state * s).coeff n = state.scale

private theorem advance_shift (p : QRPolynomial) (k : Nat) (hk : 0 < k) :
    (X * p).coeff k = p.coeff (k - 1) := by
  cases k with
  | zero => omega
  | succ j => simp

private theorem keep_previous (s : QRPolynomial) (n : Nat) (state : LocatorState)
    (inv : LocatorInvariant s n state) (c : QRPolynomial)
    (connected : Connection s c state.span (n + 1)) :
    LocatorInvariant s (n + 1) {state with current := c, shift := state.shift + 1} := by
  refine ⟨connected, by exact inv.span_le.trans (Nat.le_succ n), inv.previous_degree, by simp,
    ?_, inv.nonzero_scale, ?_, ?_⟩
  · dsimp
    have := inv.offset
    have := inv.span_le
    omega
  · intro k hs hk
    change state.previousSpan + (state.shift + 1) ≤ k at hs
    change ((X ^ (state.shift + 1) * state.previous) * s).coeff k = 0
    rw [pow_succ', mul_assoc, mul_assoc, advance_shift _ _ (by omega)]
    simpa [shifted, mul_assoc] using inv.previous_vanishes (k - 1) (by omega) (by omega)
  · intro hs
    change state.previousSpan + (state.shift + 1) ≤ n + 1 at hs
    change ((X ^ (state.shift + 1) * state.previous) * s).coeff (n + 1) = state.scale
    rw [pow_succ', mul_assoc, mul_assoc, advance_shift _ _ (by omega)]
    simpa [shifted, mul_assoc] using inv.previous_discrepancy (by omega)

private theorem updated_connection (s : QRPolynomial) (n : Nat) (state : LocatorState)
    (inv : LocatorInvariant s n state) (span : Nat) (hc : state.span ≤ span)
    (hb : state.previousSpan + state.shift ≤ span) :
    Connection s (state.current - C ((state.current * s).coeff n / state.scale) * shifted state)
      span (n + 1) := by
  refine ⟨?_, ?_, ?_⟩
  · have h : ¬state.shift ≤ 0 := by have := inv.positive_shift; omega
    simp only [coeff_sub, shifted, coeff_C_mul, coeff_X_pow_mul', h, ite_false,
      mul_zero, sub_zero, inv.connection.constant]
  · have shiftedDegree : (shifted state).natDegree ≤ state.previousSpan + state.shift := by
      unfold shifted
      exact (natDegree_mul_le_of_le (natDegree_X_pow_le _) inv.previous_degree).trans (by omega)
    have updatedDegree :
        (C ((state.current * s).coeff n / state.scale) * shifted state).natDegree ≤ span := by
      have h : (C ((state.current * s).coeff n / state.scale)).natDegree ≤ 0 := by simp
      simpa using natDegree_mul_le_of_le h (shiftedDegree.trans hb)
    simpa using natDegree_sub_le_of_le (inv.connection.degree.trans hc) updatedDegree
  · intro k hl hk
    rw [sub_mul, coeff_sub, mul_assoc, coeff_C_mul]
    rcases Nat.lt_or_eq_of_le (show k ≤ n by omega) with ht | rfl
    · rw [inv.connection.vanishes _ (by omega) ht, inv.previous_vanishes _ (by omega) ht]
      simp
    · rw [inv.previous_discrepancy (by omega), div_mul_cancel₀ _ inv.nonzero_scale, sub_self]

theorem locator_step_invariant (s : QRPolynomial) (n : Nat) (state : LocatorState)
    (inv : LocatorInvariant s n state) : LocatorInvariant s (n + 1) (locatorStep s n state) := by
  by_cases hd : (state.current * s).coeff n = 0
  · simp only [locatorStep, hd, ite_true]
    refine keep_previous s n state inv state.current ⟨inv.connection.constant, inv.connection.degree, ?_⟩
    intro k hl hk
    rcases Nat.lt_or_eq_of_le (show k ≤ n by omega) with ht | rfl
    · exact inv.connection.vanishes _ hl ht
    · exact hd
  by_cases grow : 2 * state.span ≤ n
  · simp only [locatorStep, hd, grow, ite_false, ite_true]
    let span := n + 1 - state.span
    have current := updated_connection s n state inv span (by dsimp [span]; omega) (by
      exact inv.offset.le)
    refine ⟨current, by dsimp; omega, inv.connection.degree, by simp,
      ?_, hd, ?_, ?_⟩
    · dsimp
      have := inv.span_le
      omega
    · intro k hl hk
      change state.span + 1 ≤ k at hl
      change ((X ^ 1 * state.current) * s).coeff k = 0
      rw [pow_one, mul_assoc, advance_shift _ _ (by omega)]
      exact inv.connection.vanishes _ (by omega) (by omega)
    · intro _
      change ((X ^ 1 * state.current) * s).coeff (n + 1) = _
      rw [pow_one, mul_assoc, advance_shift _ _ (by omega)]
      rfl
  · simp only [locatorStep, hd, grow, ite_false]
    apply keep_previous s n state inv
    apply updated_connection s n state inv state.span (le_refl _)
    have := inv.offset
    omega

theorem locator_invariant (s : QRPolynomial) (n : Nat) : LocatorInvariant s n (locatorModel s n) := by
  induction n with
  | zero =>
    refine ⟨⟨by simp [locatorModel], by simp [locatorModel], by omega⟩,
      by simp [locatorModel], by simp [locatorModel], by simp [locatorModel], by simp [locatorModel], ?_, ?_, ?_⟩
    · change (1 : Element) ≠ 0
      exact one_ne_zero
    · omega
    · simp [locatorModel]
  | succ n ih => exact locator_step_invariant s n _ ih

private theorem discrepancy_convolution (p q : QRPolynomial) (n l r : Nat)
    (bounds : l + r ≤ n) (degree : q.natDegree ≤ r) (constant : q.coeff 0 = 1)
    (earlier : ∀ i, l ≤ i → i < n → p.coeff i = 0) :
    (p * q).coeff n = p.coeff n := by
  rw [coeff_mul, Finset.sum_eq_single (n, 0)]
  · simp [constant]
  · intro ij hm hd
    rcases ij with ⟨i, j⟩
    have hj : i + j = n := Finset.mem_antidiagonal.mp hm
    by_cases h : r < j
    · rw [coeff_eq_zero_of_natDegree_lt (degree.trans_lt h), mul_zero]
    · have hi : i < n := by
        by_contra hh
        apply hd
        exact Prod.ext (by omega) (by omega)
      rw [earlier i (by omega) hi, zero_mul]
  · simp

/-- A nonzero discrepancy forces every recurrence for the longer prefix to
have span at least the complementary span. Compare the same coefficient of
the two orders of the product of the two recurrences and the syndrome. -/
theorem discrepancy_lower_bound (s c other : QRPolynomial) (n l r : Nat)
    (current : Connection s c l n) (discrepancy : (c * s).coeff n ≠ 0)
    (alternative : Connection s other r (n + 1)) : n + 1 ≤ l + r := by
  by_contra h
  have bound : l + r ≤ n := by omega
  apply discrepancy
  calc
    (c * s).coeff n = ((c * s) * other).coeff n :=
      (discrepancy_convolution (c * s) other n l r bound alternative.degree
        alternative.constant current.vanishes).symm
    _ = ((other * s) * c).coeff n := by congr 1; ac_rfl
    _ = (other * s).coeff n :=
      discrepancy_convolution (other * s) c n r l (by omega) current.degree
        current.constant (fun i hi hj => alternative.vanishes i hi (by omega))
    _ = 0 := alternative.vanishes n (by omega) (by omega)

/-- When the true QR error recurrence fits the radius, every prefix of the
locator loop fits it. In particular the production early rejection is unreachable. -/
theorem locator_span_le (s trueLocator : QRPolynomial) (n parity errors : Nat)
    (hn : n ≤ parity) (trueConnection : Connection s trueLocator errors parity) :
    (locatorModel s n).span ≤ errors := by
  induction n with
  | zero => simp [locatorModel]
  | succ n ih =>
    have smaller := ih (by omega)
    let state := locatorModel s n
    change (locatorStep s n state).span ≤ errors
    by_cases hd : (state.current * s).coeff n = 0
    · simpa only [locatorStep, hd, ite_true] using smaller
    by_cases grow : 2 * state.span ≤ n
    · simp only [locatorStep, hd, grow, ite_false, ite_true]
      have lower := discrepancy_lower_bound s state.current trueLocator n state.span errors
        (locator_invariant s n).connection hd
        ⟨trueConnection.constant, trueConnection.degree,
          fun k hl hk => trueConnection.vanishes k hl (by omega)⟩
      omega
    · simpa only [locatorStep, hd, grow, ite_false] using smaller

theorem locator_never_rejects (s trueLocator : QRPolynomial) (n parity errors : Nat)
    (processed : n ≤ parity) (radius : 2 * errors ≤ parity)
    (connection : Connection s trueLocator errors parity) :
    locatorLimited s parity n = some (locatorModel s n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have bound := locator_span_le s trueLocator (n + 1) parity errors processed connection
    have within : ¬parity < 2 * (locatorStep s n (locatorModel s n)).span := by
      change (locatorStep s n (locatorModel s n)).span ≤ errors at bound
      omega
    simp [locatorLimited, locatorModel, ih (by omega), within]

/-- The locator loop reads exactly the in-range syndrome coefficients. The
constant term supplies the initial discrepancy before the loop adds the rest. -/
theorem locator_discrepancy_loop (s : QRPolynomial) (n : Nat) (state : LocatorState)
    (inv : LocatorInvariant s n state) :
    (state.current * s).coeff n = s.coeff n +
      ∑ i ∈ Finset.range state.span, state.current.coeff (i + 1) * s.coeff (n - (i + 1)) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => state.current.coeff i * s.coeff j) n]
  have sumCut :
      (∑ i ∈ Finset.range (state.span + 1), state.current.coeff i * s.coeff (n - i)) =
      ∑ i ∈ Finset.range (n + 1), state.current.coeff i * s.coeff (n - i) := by
    apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ inv.span_le))
    intro i _ hl
    have hi : state.span < i := by simpa using (show ¬i < state.span + 1 from fun h =>
      hl (Finset.mem_range.mpr h))
    rw [coeff_eq_zero_of_natDegree_lt (inv.connection.degree.trans_lt hi), zero_mul]
  rw [← sumCut, Finset.sum_range_succ']
  simp [inv.connection.constant, add_comm]

/-- The shifted backup update changes only indices visited by the inner loop.
Subtraction in the QR field is the same XOR that the TypeScript uses. -/
theorem locator_update_loop (state : LocatorState) (amount : Element) (i : Nat) :
    (state.current - C amount * shifted state).coeff i =
      state.current.coeff i +
        if state.shift ≤ i then amount * state.previous.coeff (i - state.shift) else 0 := by
  have neg (a : Element) : -a = a := rfl
  rw [coeff_sub, coeff_C_mul, shifted, coeff_X_pow_mul', sub_eq_add_neg, neg]
  split <;> simp_all

private def updateSlots (current previous : Nat → Element) (shift : Nat) (amount : Element) :
    Nat → Nat → Element
  | 0 => current
  | n + 1 =>
    let written := updateSlots current previous shift amount n
    Function.update written (n + shift) (written (n + shift) + amount * previous n)

private theorem update_slots (current previous : Nat → Element) (shift : Nat) (amount : Element)
    (count i : Nat) :
    updateSlots current previous shift amount count i =
      current i + if shift ≤ i ∧ i - shift < count then amount * previous (i - shift) else 0 := by
  induction count with
  | zero => simp [updateSlots]
  | succ n ih =>
    by_cases atIndex : i = n + shift
    · subst i
      have h : n + shift - shift = n := by omega
      simp [updateSlots, ih, h]
    · have h : (shift ≤ i ∧ i - shift < n + 1) ↔ (shift ≤ i ∧ i - shift < n) := by omega
      simp only [updateSlots, Function.update_of_ne atIndex, ih, h]

/-- The in-place XOR updates read the saved polynomial and write disjoint
slots. Cells past the saved span contribute zero. -/
theorem locator_update_slots (s : QRPolynomial) (n : Nat) (state : LocatorState)
    (inv : LocatorInvariant s n state) (amount : Element) (i : Nat) :
    updateSlots state.current.coeff state.previous.coeff state.shift amount (state.previousSpan + 1) i =
      (state.current - C amount * shifted state).coeff i := by
  rw [update_slots, locator_update_loop]
  by_cases h : state.shift ≤ i
  · by_cases within : i - state.shift < state.previousSpan + 1
    · simp [h, within]
    · have zero : state.previous.coeff (i - state.shift) = 0 :=
        coeff_eq_zero_of_natDegree_lt (inv.previous_degree.trans_lt (by omega))
      simp [h, within, zero]
  · simp [h]

/-- Typed-array reads and writes in this iteration stay within the allocated
syndrome and current-locator buffers. -/
theorem locator_buffer_bounds (s : QRPolynomial) (n parity : Nat) (state : LocatorState)
    (inv : LocatorInvariant s n state) (hn : n < parity) :
    (∀ i ≤ state.span, i ≤ n ∧ n - i < parity) ∧
      (∀ i ≤ state.previousSpan, i + state.shift ≤ parity) := by
  have := inv.span_le
  have := inv.offset
  constructor <;> intro i hi <;> omega

end
end QR.ReedSolomon
