import LemmaScript
import Mathlib.Algebra.Field.MinimalAxioms

namespace QR.GF256

abbrev Byte := BitVec 8

def add (a b : Byte) : Byte := a ^^^ b

/-- Multiply by X modulo X⁸ + X⁴ + X³ + X² + 1. -/
def step (a : Byte) : Byte :=
  (a <<< 1) ^^^ (if a.getLsbD 7 then 0x1d else 0)

private def product : Nat → Byte → Byte → Byte
  | 0, _, _ => 0
  | n + 1, a, b =>
    add (if b.getLsbD 0 then a else 0) (product n (step a) (b >>> 1))

/-- Carryless polynomial product, reduced by the QR field polynomial. -/
def mul (a b : Byte) : Byte := product 8 a b

theorem step_add (a b : Byte) : step (add a b) = add (step a) (step b) := by
  unfold step add
  rw [BitVec.shiftLeft_xor_distrib, BitVec.getLsbD_xor]
  cases ha : a.getLsbD 7 <;> cases hb : b.getLsbD 7 <;> simp_all
  · ac_rfl
  · ac_rfl
  · calc
      _ = (a <<< 1 ^^^ b <<< 1) ^^^ ((0x1d : Byte) ^^^ 0x1d) := by simp
      _ = _ := by ac_rfl

theorem mul_zero (a : Byte) : mul a 0 = 0 := by
  simp [mul, product, add]

private theorem zero_product (n : Nat) (b : Byte) : product n 0 b = 0 := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    have h : step 0 = 0 := by decide
    rw [product, h, ih, ite_self]
    rfl

theorem zero_mul (b : Byte) : mul 0 b = 0 := zero_product 8 b

private theorem one_products :
    (List.finRange 256).all (fun i =>
      let a := BitVec.ofNat 8 i.val
      mul 1 a == a) = true := by
  decide +kernel

theorem one_mul (a : Byte) : mul 1 a = a := by
  simpa using List.all_eq_true.mp one_products a.toFin (by simp)

private theorem step_product (n : Nat) (a b : Byte) :
    step (product n a b) = product n (step a) b := by
  induction n generalizing a b with
  | zero => change step 0 = 0; decide
  | succ n ih =>
    simp only [product, step_add, ih]
    split <;> rfl

theorem step_mul (a b : Byte) : step (mul a b) = mul (step a) b :=
  step_product 8 a b

def power : Nat → Byte
  | 0 => 1
  | n + 1 => step (power n)

theorem power_add (m n : Nat) : power (m + n) = mul (power m) (power n) := by
  induction m with
  | zero => rw [Nat.zero_add, power, one_mul]
  | succ m ih =>
    rw [Nat.succ_add]
    change step (power (m + n)) = mul (step (power m)) (power n)
    rw [ih, step_mul]

theorem cycle : power 255 = 1 := by decide +kernel

def powerTable : Array Byte := Array.ofFn fun i : Fin 510 => power i.val

set_option maxRecDepth 10000 in
theorem power_at (i : Nat) (h : i < 510) : powerTable[i]! = power i := by
  have hi : i < powerTable.size := by simpa [powerTable] using h
  exact (getElem!_pos powerTable i hi).trans (Array.getElem_ofFn hi)

private def logs : Array (Fin 255) :=
  (List.finRange 255).foldl (fun table i => table.set! (power i.val).toNat i)
    (Array.replicate 256 0)

def log (a : Byte) : Fin 255 := logs[a.toNat]!

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cycle_enumerated :
    (List.finRange 255).all (fun i => power i.val != 0 && log (power i.val) == i) = true := by
  decide +kernel

theorem log_power (i : Fin 255) : log (power i.val) = i := by
  have h := List.all_eq_true.mp cycle_enumerated i (by simp)
  have both : power i.val ≠ 0 ∧ log (power i.val) = i := by simpa using h
  exact both.2

theorem power_ne_zero (i : Fin 255) : power i.val ≠ 0 := by
  have h := List.all_eq_true.mp cycle_enumerated i (by simp)
  have both : power i.val ≠ 0 ∧ log (power i.val) = i := by simpa using h
  exact both.1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem bytes_enumerated :
    (List.finRange 256).all (fun i =>
      let a := BitVec.ofNat 8 i.val
      a == 0 || power (log a).val == a) = true := by
  decide +kernel

theorem power_log (a : Byte) (ha : a ≠ 0) : power (log a).val = a := by
  change a ≠ 0#8 at ha
  have h := List.all_eq_true.mp bytes_enumerated a.toFin (by simp)
  simpa [ha] using h

theorem mul_comm (a b : Byte) : mul a b = mul b a := by
  by_cases ha : a = 0
  · simp only [ha, zero_mul, mul_zero]
  by_cases hb : b = 0
  · simp only [hb, zero_mul, mul_zero]
  calc
    mul a b = power ((log a).val + (log b).val) := by
      rw [power_add, power_log a ha, power_log b hb]
    _ = power ((log b).val + (log a).val) := by rw [Nat.add_comm]
    _ = mul b a := by rw [power_add, power_log a ha, power_log b hb]

private theorem power_mul_add (n : Nat) (b c : Byte) :
    mul (power n) (add b c) = add (mul (power n) b) (mul (power n) c) := by
  induction n with
  | zero => simp only [power, one_mul]
  | succ n ih => simp only [power, ← step_mul, ih, step_add]

theorem mul_add (a b c : Byte) : mul a (add b c) = add (mul a b) (mul a c) := by
  by_cases ha : a = 0
  · simp only [ha, zero_mul]; rfl
  simpa only [power_log a ha] using power_mul_add (log a).val b c

theorem mul_step (a b : Byte) : mul a (step b) = step (mul a b) := by
  rw [mul_comm a, mul_comm a b, step_mul]

private theorem mul_product (n : Nat) (a b c : Byte) :
    mul a (product n b c) = product n (mul a b) c := by
  induction n generalizing b c with
  | zero => exact mul_zero a
  | succ n ih =>
    rw [product, product, mul_add, ih, mul_step]
    split
    · rfl
    · rw [mul_zero]

theorem mul_assoc (a b c : Byte) : mul (mul a b) c = mul a (mul b c) :=
  (mul_product 8 a b c).symm

def inv (a : Byte) : Byte := if a = 0 then 0 else power (255 - (log a).val)

theorem mul_inv (a : Byte) (ha : a ≠ 0) : mul a (inv a) = 1 := by
  calc
    mul a (inv a) = mul (power (log a).val) (power (255 - (log a).val)) := by
      simp only [inv, ha, ite_false, power_log a ha]
    _ = power 255 := by
      rw [← power_add]
      have h := (log a).isLt
      rw [show (log a).val + (255 - (log a).val) = 255 by omega]
    _ = 1 := cycle

theorem table_indices (a b : Byte) :
    (log a).val + (log b).val < 510 ∧ 255 + (log a).val - (log b).val < 510 := by
  have ha := (log a).isLt
  have hb := (log b).isLt
  omega

/-- The index formula used by the compiled lookup, with index range 0–508. -/
def tableMul (a b : Byte) : Byte :=
  if a = 0 ∨ b = 0 then 0 else powerTable[(log a).val + (log b).val]!

theorem tableMul_eq (a b : Byte) : tableMul a b = mul a b := by
  by_cases ha : a = 0
  · simp only [tableMul, ha, true_or, ite_true, mul_comm 0 b, mul_zero]
  by_cases hb : b = 0
  · simp only [tableMul, hb, or_true, ite_true, mul_zero]
  simp only [tableMul, ha, hb, or_self, ite_false, power_at _ (table_indices a b).1,
    power_add, power_log a ha, power_log b hb]

/-- Subtract generator exponents in the second period to keep the index nonnegative. -/
def tableDiv (a b : Byte) : Byte :=
  if a = 0 then 0 else powerTable[255 + (log a).val - (log b).val]!

theorem tableDiv_eq (a b : Byte) (hb : b ≠ 0) : tableDiv a b = mul a (inv b) := by
  by_cases ha : a = 0
  · simp only [tableDiv, ha, ite_true, mul_comm 0 (inv b), mul_zero]
  have h := (log b).isLt
  have index : 255 + (log a).val - (log b).val = (log a).val + (255 - (log b).val) := by
    omega
  simp only [tableDiv, ha, inv, hb, ite_false, power_at _ (table_indices a b).2]
  rw [index, power_add, power_log a ha]

theorem points_injective : Function.Injective (fun i : Fin 255 => power i.val) := by
  intro i j h
  simpa only [log_power] using congrArg log h

-- Keep field multiplication distinct from BitVec's integer multiplication.
structure Element where
  byte : Byte
  deriving DecidableEq

instance : Zero Element := ⟨⟨0⟩⟩
instance : One Element := ⟨⟨1⟩⟩
instance : Add Element := ⟨fun a b => ⟨add a.byte b.byte⟩⟩
instance : Neg Element := ⟨id⟩
instance : Mul Element := ⟨fun a b => ⟨mul a.byte b.byte⟩⟩
instance : Inv Element := ⟨fun a => ⟨inv a.byte⟩⟩

private theorem add_assoc (a b c : Byte) : add (add a b) c = add a (add b c) := by
  exact BitVec.xor_assoc a b c

private theorem zero_add (a : Byte) : add 0 a = a := by
  exact BitVec.zero_xor

private theorem add_self (a : Byte) : add a a = 0 := by
  exact BitVec.xor_self

instance : Field Element := Field.ofMinimalAxioms Element
  (fun a b c => congrArg Element.mk (add_assoc a.byte b.byte c.byte))
  (fun a => congrArg Element.mk (zero_add a.byte))
  (fun a => congrArg Element.mk (add_self a.byte))
  (fun a b c => congrArg Element.mk (mul_assoc a.byte b.byte c.byte))
  (fun a b => congrArg Element.mk (mul_comm a.byte b.byte))
  (fun a => congrArg Element.mk (one_mul a.byte))
  (fun a ha => congrArg Element.mk (mul_inv a.byte (fun h => ha (by cases a; cases h; rfl))))
  rfl
  (fun a b c => congrArg Element.mk (mul_add a.byte b.byte c.byte))
  ⟨0, 1, by decide⟩

def point (i : Nat) : Element := ⟨power i⟩

theorem qr_polynomial : point 8 = point 4 + point 3 + point 2 + 1 := by
  decide +kernel

theorem point_pow (i k : Nat) : point i ^ k = point (i * k) := by
  induction k with
  | zero => simp [point]; rfl
  | succ k ih =>
    rw [pow_succ, ih, Nat.mul_succ]
    exact congrArg Element.mk (power_add _ _).symm

end QR.GF256
