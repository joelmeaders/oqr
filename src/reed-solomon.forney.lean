import «reed-solomon.locator»
import «reed-solomon.proof»
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring

namespace QR.ReedSolomon

open Polynomial
open QR.GF256 (Element)

noncomputable section

private def factor (location : Element) : QRPolynomial := 1 - C location * X

def errorLocator : List (Element × Element) → QRPolynomial
  | [] => 1
  | (location, _) :: tail => factor location * errorLocator tail

/-- Low-degree numerator of the error syndrome sum. Each error contributes
its magnitude times all the locator factors for the other errors. -/
def errorEvaluator : List (Element × Element) → QRPolynomial
  | [] => 0
  | (location, magnitude) :: tail =>
    C magnitude * errorLocator tail + factor location * errorEvaluator tail

private def geom (location : Element) : Nat → QRPolynomial
  | 0 => 0
  | n + 1 => geom location n + (C location * X) ^ n

def errorSyndromes (parity : Nat) : List (Element × Element) → QRPolynomial
  | [] => 0
  | (location, magnitude) :: tail =>
    C magnitude * geom location parity + errorSyndromes parity tail

private theorem geom_coeff (location : Element) (length k : Nat) :
    (geom location length).coeff k = if k < length then location ^ k else 0 := by
  induction length with
  | zero => simp [geom]
  | succ n ih =>
    rw [geom, coeff_add, ih, mul_pow, ← map_pow, coeff_C_mul_X_pow]
    by_cases hn : k < n
    · simp [hn, show k < n + 1 by omega, show k ≠ n by omega]
    by_cases he : k = n
    · subst k; simp
    · simp [hn, he, show ¬k < n + 1 by omega]

theorem error_syndromes_coeff (errors : List (Element × Element)) (parity k : Nat)
    (hk : k < parity) : (errorSyndromes parity errors).coeff k = moment k errors := by
  induction errors with
  | nil => simp [errorSyndromes, moment]
  | cons error tail ih =>
    rcases error with ⟨x, e⟩
    simp [errorSyndromes, moment, coeff_C_mul, geom_coeff, hk, ih]

theorem error_syndromes_high (errors : List (Element × Element)) (parity k : Nat)
    (hk : parity ≤ k) : (errorSyndromes parity errors).coeff k = 0 := by
  induction errors with
  | nil => simp [errorSyndromes]
  | cons error tail ih =>
    rcases error with ⟨x, e⟩
    simp [errorSyndromes, coeff_C_mul, geom_coeff, Nat.not_lt.mpr hk, ih]

private theorem factor_geom (location : Element) (parity : Nat) :
    factor location * geom location parity = 1 - (C location * X) ^ parity := by
  induction parity with
  | zero => simp [geom]
  | succ n ih =>
    rw [geom, mul_add, ih, pow_succ]
    unfold factor
    ring

theorem key_equation (errors : List (Element × Element)) (parity : Nat) :
    ∃ rest : QRPolynomial,
      errorLocator errors * errorSyndromes parity errors =
        errorEvaluator errors + X ^ parity * rest := by
  induction errors with
  | nil => exact ⟨0, by simp [errorLocator, errorSyndromes, errorEvaluator]⟩
  | cons error tail ih =>
    rcases error with ⟨x, e⟩
    obtain ⟨rest, hr⟩ := ih
    refine ⟨factor x * rest - C e * errorLocator tail * (C x) ^ parity, ?_⟩
    simp only [errorLocator, errorSyndromes, errorEvaluator]
    calc
      _ = C e * errorLocator tail * (factor x * geom x parity) +
          factor x * (errorLocator tail * errorSyndromes parity tail) := by ring
      _ = _ := by rw [factor_geom, hr, mul_pow]; ring

private theorem factor_degree (x : Element) : (factor x).natDegree ≤ 1 := by
  unfold factor
  have h : (C x).natDegree ≤ 0 := by simp
  have hx : (C x * X).natDegree ≤ 1 := by
    simpa using natDegree_mul_le_of_le h (natDegree_X (R := Element)).le
  simpa using natDegree_sub_le_of_le (by simp : (1 : QRPolynomial).natDegree ≤ 1) hx

theorem true_locator_degree (errors : List (Element × Element)) :
    (errorLocator errors).natDegree ≤ errors.length := by
  induction errors with
  | nil => simp [errorLocator]
  | cons error tail ih =>
    rcases error with ⟨x, e⟩
    simpa [errorLocator, Nat.add_comm] using natDegree_mul_le_of_le (factor_degree x) ih

private theorem evaluator_coeff_zero (errors : List (Element × Element)) (k : Nat)
    (hk : errors.length ≤ k) : (errorEvaluator errors).coeff k = 0 := by
  induction errors generalizing k with
  | nil => simp [errorEvaluator]
  | cons error tail ih =>
    rcases error with ⟨x, e⟩
    have tail_deg := true_locator_degree tail
    have h : tail.length < k := by simpa using hk
    have coeff_tail := ih k h.le
    have shifted : (X * errorEvaluator tail).coeff k = 0 := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      exact (coeff_X_mul (errorEvaluator tail) j).trans (ih j (by omega))
    simp only [errorEvaluator, factor, coeff_add, coeff_C_mul, sub_mul, one_mul, coeff_sub,
      mul_assoc, coeff_C_mul, coeff_tail, shifted, coeff_eq_zero_of_natDegree_lt (tail_deg.trans_lt h),
      mul_zero, sub_zero, add_zero]

theorem evaluator_from_low_coefficients (errors : List (Element × Element)) (parity k : Nat)
    (hk : k < parity) :
    (errorLocator errors * errorSyndromes parity errors).coeff k =
      (errorEvaluator errors).coeff k := by
  obtain ⟨rest, h⟩ := key_equation errors parity
  have hh : ¬parity ≤ k := by omega
  rw [h, coeff_add]
  simp only [coeff_X_pow_mul', hh, ite_false, add_zero]

theorem true_locator_connection (errors : List (Element × Element)) (parity : Nat) :
    Connection (errorSyndromes parity errors) (errorLocator errors) errors.length parity := by
  refine ⟨?_, true_locator_degree errors, ?_⟩
  · induction errors with
    | nil => simp [errorLocator]
    | cons error tail ih =>
      rcases error with ⟨x, e⟩
      simp [errorLocator, factor, coeff_mul, ih]
  · intro k hl hk
    rw [evaluator_from_low_coefficients errors parity k hk]
    exact evaluator_coeff_zero errors k hl

private theorem factor_eval (x r : Element) : (factor x).eval r = 1 - x * r := by
  simp [factor]

private theorem factor_derivative (x : Element) : derivative (factor x) = C (-x) := by
  simp [factor]

theorem error_locator_roots (errors : List (Element × Element)) (r : Element) :
    (errorLocator errors).eval r = 0 ↔ ∃ error ∈ errors, error.1 * r = 1 := by
  induction errors with
  | nil => simp [errorLocator]
  | cons error tail ih =>
    rcases error with ⟨x, e⟩
    rw [errorLocator, eval_mul, mul_eq_zero, factor_eval, sub_eq_zero, ih]
    constructor
    · rintro (h | ⟨error, hm, he⟩)
      · exact ⟨(x, e), by simp, h.symm⟩
      · exact ⟨error, List.mem_cons_of_mem _ hm, he⟩
    · rintro ⟨error, hm, he⟩
      rcases List.mem_cons.mp hm with rfl | ht
      · exact Or.inl he.symm
      · exact Or.inr ⟨error, ht, he⟩

private theorem point_of_inverse (x y : Element) (hx : x ≠ 0) (h : y * x⁻¹ = 1) :
    y = x := by
  exact mul_right_cancel₀ (inv_ne_zero hx) (h.trans (mul_inv_cancel₀ hx).symm)

private theorem eval_derivative_factor (x r : Element) (tail : List (Element × Element)) :
    (derivative (factor x * errorLocator tail)).eval r =
      -x * (errorLocator tail).eval r + (factor x).eval r * (derivative (errorLocator tail)).eval r := by
  simp [derivative_mul, factor_derivative]

/-- At a QR error location the derivative is nonzero and the evaluator
quotient returns the error magnitude. -/
theorem forney_at_error (errors : List (Element × Element)) (x e : Element)
    (nonzero : x ≠ 0) (member : (x, e) ∈ errors)
    (distinct : errors.Pairwise (fun a b => a.1 ≠ b.1)) :
    let r := x⁻¹
    (derivative (errorLocator errors)).eval r ≠ 0 ∧
      x * (errorEvaluator errors).eval r / (derivative (errorLocator errors)).eval r = e := by
  change (derivative (errorLocator errors)).eval x⁻¹ ≠ 0 ∧ _
  have hs : -x = x := rfl
  have factorZero : (factor x).eval x⁻¹ = 0 := by
    rw [factor_eval, mul_inv_cancel₀ nonzero, sub_self]
  suffices h : (derivative (errorLocator errors)).eval x⁻¹ ≠ 0 ∧
      x * (errorEvaluator errors).eval x⁻¹ = e * (derivative (errorLocator errors)).eval x⁻¹ by
    exact ⟨h.1, (div_eq_iff h.1).mpr h.2⟩
  induction errors with
  | nil => simp at member
  | cons error tail ih =>
    rcases error with ⟨y, a⟩
    rw [List.pairwise_cons] at distinct
    rcases List.mem_cons.mp member with eq | inTail
    · cases eq
      have tailAtRoot : (errorLocator tail).eval x⁻¹ ≠ 0 := by
        intro hz
        obtain ⟨other, hm, he⟩ := (error_locator_roots tail x⁻¹).mp hz
        exact (distinct.1 other hm) (point_of_inverse x other.1 nonzero he).symm
      simp only [errorLocator, errorEvaluator, eval_add, eval_mul, eval_C,
        eval_derivative_factor, factorZero, zero_mul, add_zero, hs]
      exact ⟨mul_ne_zero nonzero tailAtRoot, by ring⟩
    · have rest := ih inTail distinct.2
      have tailZero : (errorLocator tail).eval x⁻¹ = 0 :=
        (error_locator_roots tail x⁻¹).mpr ⟨(x, e), inTail, mul_inv_cancel₀ nonzero⟩
      have firstNonzero : (factor y).eval x⁻¹ ≠ 0 := by
        rw [factor_eval, sub_ne_zero]
        intro he
        exact (distinct.1 (x, e) inTail) (point_of_inverse x y nonzero he.symm)
      simp only [errorLocator, errorEvaluator, eval_derivative_factor, eval_add, eval_mul,
        eval_C, tailZero, mul_zero, zero_add]
      refine ⟨mul_ne_zero firstNonzero rest.1, ?_⟩
      rw [show x * ((factor y).eval x⁻¹ * (errorEvaluator tail).eval x⁻¹) =
        (factor y).eval x⁻¹ * (x * (errorEvaluator tail).eval x⁻¹) by ring, rest.2]
      ring

private theorem cast_degree (n : Nat) : (n : Element) = if n % 2 = 0 then 0 else 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, ih]
    by_cases h : n % 2 = 0
    · simp [h, show (n + 1) % 2 = 1 by omega]
    · simp only [h, ite_false, show (n + 1) % 2 = 0 by omega, ite_true]
      decide +kernel

/-- Characteristic two gives exactly the alternating coefficients written
by the derivative loop in the QR repair path. -/
theorem forney_derivative_coeff (p : QRPolynomial) (i : Nat) :
    (derivative p).coeff i = if i % 2 = 0 then p.coeff (i + 1) else 0 := by
  rw [coeff_derivative, ← Nat.cast_succ, cast_degree]
  by_cases h : i % 2 = 0
  · simp only [h, show (i + 1) % 2 = 1 by omega, Nat.one_ne_zero, ite_false, ite_true, mul_one]
  · simp only [h, show (i + 1) % 2 = 0 by omega, ite_false, ite_true, mul_zero]

private theorem geom_convolution (c : QRPolynomial) (x : Element) (parity k : Nat)
    (hx : x ≠ 0) (degree : c.natDegree ≤ k) (hk : k < parity) :
    (c * geom x parity).coeff k = x ^ k * c.eval x⁻¹ := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => c.coeff i * (geom x parity).coeff j) k,
    eval_eq_sum_range' (n := k + 1) (by omega), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hik : i ≤ k := by simpa using Finset.mem_range.mp hi
  simp only [geom_coeff, show k - i < parity by omega, ite_true]
  have hexp : x ^ k * (x⁻¹) ^ i = x ^ (k - i) := calc
    x ^ k * (x⁻¹) ^ i = x ^ (k - i + i) * (x⁻¹) ^ i := by rw [Nat.sub_add_cancel hik]
    _ = x ^ (k - i) := by rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hx, one_pow, mul_one]
  rw [show x ^ k * (c.coeff i * (x⁻¹) ^ i) =
    c.coeff i * (x ^ k * (x⁻¹) ^ i) by ring, hexp]

private def weighted (c : QRPolynomial) (start : Nat) (errors : List (Element × Element)) :
    List (Element × Element) :=
  errors.map fun (x, e) => (x, e * c.eval x⁻¹ * x ^ start)

private theorem weighted_convolution (c : QRPolynomial) (errors : List (Element × Element))
    (parity start k : Nat) (hk : start + k < parity) (degree : c.natDegree ≤ start)
    (locations : ∀ x ∈ errors, x.1 ≠ 0) :
    (c * errorSyndromes parity errors).coeff (start + k) = moment k (weighted c start errors) := by
  induction errors with
  | nil => simp [errorSyndromes, weighted, moment]
  | cons error tail ih =>
    rcases error with ⟨x, e⟩
    have hx := locations (x, e) (by simp)
    have tailResult := ih (fun a ha => locations a (List.mem_cons_of_mem _ ha))
    rw [errorSyndromes, mul_add, coeff_add, tailResult]
    rw [show c * (C e * geom x parity) = C e * (c * geom x parity) by ac_rfl, coeff_C_mul,
      geom_convolution c x parity (start + k) hx (by omega) hk, pow_add]
    simp only [weighted, List.map_cons, moment]
    ring

private theorem connection_roots (c : QRPolynomial) (errors : List (Element × Element))
    (parity : Nat) (fits : 2 * errors.length ≤ parity)
    (connection : Connection (errorSyndromes parity errors) c errors.length parity)
    (locations : ∀ x ∈ errors, x.1 ≠ 0 ∧ x.2 ≠ 0)
    (distinct : errors.Pairwise (fun x y => x.1 ≠ y.1)) :
    ∀ x ∈ errors, c.eval x.1⁻¹ = 0 := by
  let terms := weighted c errors.length errors
  have count : terms.length = errors.length := by simp [terms, weighted]
  have separated : terms.Pairwise (fun x y => x.1 ≠ y.1) := by
    simpa [terms, weighted, List.pairwise_map] using distinct
  have vanish (k : Nat) (hk : k < errors.length) : moment k terms = 0 := by
    rw [← weighted_convolution c errors parity errors.length k (by omega)
      connection.degree (fun a ha => (locations a ha).1)]
    exact connection.vanishes _ (by omega) (by omega)
  have zero := eq_zero_of_syndromes errors.length terms count separated vanish
  intro x hx
  have h : x.2 * c.eval x.1⁻¹ * x.1 ^ errors.length = 0 :=
    zero _ (List.mem_map.mpr ⟨x, hx, rfl⟩)
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (pow_ne_zero _ (locations x hx).1))).resolve_left
    (locations x hx).2

private theorem count_roots (p : QRPolynomial) (xs : List Element) (nd : xs.Nodup)
    (hp : p ≠ 0) (roots : ∀ x ∈ xs, p.eval x = 0) : xs.length ≤ p.natDegree := by
  classical
  have subset : xs.toFinset ⊆ p.roots.toFinset := by
    intro x hx
    exact Multiset.mem_toFinset.mpr ((mem_roots hp).mpr (roots x (List.mem_toFinset.mp hx)))
  calc
    xs.length = xs.toFinset.card := (List.toFinset_card_of_nodup nd).symm
    _ ≤ p.roots.toFinset.card := Finset.card_le_card subset
    _ ≤ p.roots.card := Multiset.toFinset_card_le _
    _ ≤ p.natDegree := card_roots' p

/-- The final locator loop state equals the product of the factors for the
actual error positions. Its span is exactly the number of symbol errors. -/
theorem locator_recovers_errors (errors : List (Element × Element)) (parity : Nat)
    (fits : 2 * errors.length ≤ parity)
    (locations : ∀ x ∈ errors, x.1 ≠ 0 ∧ x.2 ≠ 0)
    (distinct : errors.Pairwise (fun x y => x.1 ≠ y.1)) :
    let state := locatorModel (errorSyndromes parity errors) parity
    state.span = errors.length ∧ state.current = errorLocator errors := by
  let s := errorSyndromes parity errors
  let state := locatorModel s parity
  have inv := locator_invariant s parity
  have actual := true_locator_connection errors parity
  have upper := locator_span_le s (errorLocator errors) parity parity errors.length (le_refl _) actual
  have found : Connection s state.current errors.length parity :=
    ⟨inv.connection.constant, inv.connection.degree.trans upper,
      fun k h hk => inv.connection.vanishes k (upper.trans h) hk⟩
  let roots := errors.map fun x => x.1⁻¹
  have nd : roots.Nodup := by
    change (errors.map (fun x => x.1⁻¹)).Pairwise (fun x y => x ≠ y)
    rw [List.pairwise_map]
    apply distinct.imp
    intro a b h he
    exact h (inv_injective he)
  have zeros : ∀ x ∈ roots, state.current.eval x = 0 := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact connection_roots state.current errors parity fits found locations distinct a ha
  have lower : errors.length ≤ state.span := by
    have nonzero : state.current ≠ 0 := by
      intro h
      have constant := inv.connection.constant
      change state.current.coeff 0 = 1 at constant
      rw [h, coeff_zero] at constant
      exact zero_ne_one constant
    have h := (count_roots state.current roots nd nonzero zeros).trans inv.connection.degree
    simpa [roots] using h
  refine ⟨le_antisymm upper lower, ?_⟩
  by_contra h
  have ndWithZero : (0 :: roots).Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_, nd⟩
    intro hz
    obtain ⟨e, he, invZero⟩ := List.mem_map.mp hz
    exact inv_ne_zero (locations e he).1 invZero
  have differenceZeros : ∀ x ∈ 0 :: roots, (state.current - errorLocator errors).eval x = 0 := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hr
    · rw [eval_sub, ← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero,
        inv.connection.constant, actual.constant, sub_self]
    · rw [eval_sub, zeros _ hr]
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
      rw [(error_locator_roots errors _).mpr ⟨e, he, mul_inv_cancel₀ (locations e he).1⟩, sub_zero]
  have hs := count_roots (state.current - errorLocator errors) (0 :: roots) ndWithZero
    (sub_ne_zero.mpr h) differenceZeros
  have hd := natDegree_sub_le_of_le found.degree actual.degree
  simp [roots] at hs
  omega

def lowCoefficients (p : QRPolynomial) : Nat → QRPolynomial
  | 0 => 0
  | n + 1 => lowCoefficients p n + monomial n (p.coeff n)

theorem coeff_low (p : QRPolynomial) (n i : Nat) :
    (lowCoefficients p n).coeff i = if i < n then p.coeff i else 0 := by
  induction n with
  | zero => simp [lowCoefficients]
  | succ n ih =>
    rw [lowCoefficients, coeff_add, ih, coeff_monomial]
    by_cases h : i < n
    · simp [h, show n ≠ i by omega, show i < n + 1 by omega]
    by_cases e : i = n
    · subst i; simp
    · simp [h, Ne.symm e, show ¬i < n + 1 by omega]

/-- This sum is the inner evaluator loop, with the locator coefficients in
ascending order and the syndrome index moving in the opposite direction. -/
theorem forney_evaluator_loop (s locator : QRPolynomial) (degree i : Nat) (hi : i < degree) :
    (lowCoefficients (locator * s) degree).coeff i =
      ∑ j ∈ Finset.range (i + 1), s.coeff (i - j) * locator.coeff j := by
  simp only [coeff_low, hi, ite_true, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun j k => locator.coeff j * s.coeff k) i]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm]

theorem forney_evaluator_exact (errors : List (Element × Element)) (parity : Nat)
    (fits : errors.length ≤ parity) :
    lowCoefficients (errorLocator errors * errorSyndromes parity errors) errors.length =
      errorEvaluator errors := by
  ext k
  by_cases hk : k < errors.length
  · simp only [coeff_low, hk, ite_true]
    exact evaluator_from_low_coefficients errors parity k (hk.trans_le fits)
  · simp only [coeff_low, hk, ite_false]
    exact (evaluator_coeff_zero errors k (by omega)).symm

private theorem evaluate_prefix_acc (p : QRPolynomial) (size : Nat) (atPoint initial : Element) :
    ((List.range size).reverse).foldl (fun value i => value * atPoint + p.coeff i) initial =
      initial * atPoint ^ size + (lowCoefficients p size).eval atPoint := by
  induction size generalizing initial with
  | zero => simp [lowCoefficients]
  | succ n ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.foldl_cons, ih, lowCoefficients, eval_add, eval_monomial, pow_succ]
    ring

/-- Horner reads the wire coefficients from their last occupied slot to zero. -/
theorem evaluate_loop (p : QRPolynomial) (size : Nat) (atPoint : Element) :
    ((List.range size).reverse).foldl (fun value i => value * atPoint + p.coeff i) 0 =
      (lowCoefficients p size).eval atPoint := by
  rw [evaluate_prefix_acc, zero_mul, zero_add]

theorem evaluate_occupied_buffer (p : QRPolynomial) (size : Nat) (atPoint : Element)
    (above : ∀ i, size ≤ i → p.coeff i = 0) :
    ((List.range size).reverse).foldl (fun value i => value * atPoint + p.coeff i) 0 =
      p.eval atPoint := by
  rw [evaluate_loop]
  congr 1
  ext i
  by_cases hi : i < size
  · simp [coeff_low, hi]
  · simp [coeff_low, hi, above i (by omega)]

theorem forney_derivative_buffer (locator : QRPolynomial) (span : Nat) (location : Element)
    (degree : locator.natDegree ≤ span) :
    ((List.range span).reverse).foldl (fun value i =>
      value * location + if i % 2 = 0 then locator.coeff (i + 1) else 0) 0 =
      (derivative locator).eval location := by
  simp only [← forney_derivative_coeff]
  apply evaluate_occupied_buffer
  intro i hi
  rw [forney_derivative_coeff, coeff_eq_zero_of_natDegree_lt (by omega : locator.natDegree < i + 1)]
  simp

end
end QR.ReedSolomon
