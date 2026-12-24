import «reed-solomon.refinement»

namespace QR.ReedSolomon.Target

open Program
open QR.GF256 (Element)

/-- The operations of the TypeScript subset used by the emitted module.
The indices record the representation each operation expects and returns. -/
inductive Constant : Type → Type 1
  | natural (n : Nat) : Constant Nat
  | zero : Constant Element
  | one : Constant Element
  | none : Constant (Option α)
  | missing : Constant Probe
  | badDerivative : Constant Probe

inductive Unary : Type → Type → Type 1
  | some : Unary α (Option α)
  | even : Unary Nat Bool
  | power : Unary Nat Element
  | isZero : Unary Element Bool
  | size : Unary Bytes Nat
  | zeros : Unary Bytes Bool
  | current : Unary LocatorBuffer Bytes
  | previous : Unary LocatorBuffer Bytes
  | degree : Unary LocatorBuffer Nat
  | previousDegree : Unary LocatorBuffer Nat
  | shift : Unary LocatorBuffer Nat
  | scale : Unary LocatorBuffer Element
  | correction : Unary Element Probe
  | editsCount : Unary Edits Nat

inductive Binary : Type → Type → Type → Type 1
  | plus : Binary Nat Nat Nat
  | minus : Binary Nat Nat Nat
  | le : Binary Nat Nat Bool
  | natEq : Binary Nat Nat Bool
  | add : Binary Element Element Element
  | multiply : Binary Element Element Element
  | divide : Binary Element Element Element
  | get : Binary Bytes Nat Element
  | editValue : Binary Edits Nat Element

/-- A closed operation tree uses parametric variables. Evaluation supplies
their values, and printing supplies fresh names at lexical binders. -/
inductive Expr (V : Type → Type) : Type → Type 1
  | var : V α → Expr V α
  | constant : Constant α → Expr V α
  | unary : Unary α β → Expr V α → Expr V β
  | binary : Binary α β γ → Expr V α → Expr V β → Expr V γ
  | localValue : String → Expr V α → (V α → Expr V β) → Expr V β
  | branch : Expr V Bool → Expr V α → Expr V α → Expr V α
  | optional : String → Expr V (Option α) → Expr V β → (V α → Expr V β) → Expr V β
  | bytes : Expr V Nat → (V Nat → Expr V Element) → Expr V Bytes
  | fold : FoldValue α → Expr V Nat → Expr V α → (V Nat → V α → Expr V α) → Expr V α
  | location : Expr V Bytes → Expr V Bytes → Expr V Nat → Expr V Nat →
      Expr V Nat → Expr V Element → Expr V LocatorBuffer
  | scan : Expr V Nat → Expr V Nat → (V Nat → Expr V Probe) → Expr V (Option Edits)

def lower (V : Type → Type) : Backend (Expr V) where
  bind := fun hint value body => .localValue hint value (fun x => body (.var x))
  branch := .branch
  some := .unary .some
  none := .constant .none
  optional := fun hint value empty body => .optional hint value empty (fun x => body (.var x))
  natural := fun n => .constant (.natural n)
  plus := .binary .plus
  minus := .binary .minus
  le := .binary .le
  natEq := .binary .natEq
  even := .unary .even
  zero := .constant .zero
  one := .constant .one
  add := .binary .add
  multiply := .binary .multiply
  divide := .binary .divide
  power := .unary .power
  isZero := .unary .isZero
  size := .unary .size
  get := .binary .get
  zeros := .unary .zeros
  bytes := fun n body => .bytes n (fun i => body (.var i))
  fold := fun kind n start step => .fold kind n start (fun i value => step (.var i) (.var value))
  locatorState := .location
  current := .unary .current
  previous := .unary .previous
  degree := .unary .degree
  previousDegree := .unary .previousDegree
  shift := .unary .shift
  scale := .unary .scale
  missing := .constant .missing
  badDerivative := .constant .badDerivative
  correction := .unary .correction
  scan := fun n budget probe => .scan n budget (fun i => probe (.var i))
  editsCount := .unary .editsCount
  editValue := .binary .editValue

def evaluateConstant : Constant α → α
  | .natural n => native.natural n
  | .zero => native.zero
  | .one => native.one
  | .none => native.none
  | .missing => native.missing
  | .badDerivative => native.badDerivative

def evaluateUnary : Unary α β → α → β
  | .some => native.some
  | .even => native.even
  | .power => native.power
  | .isZero => native.isZero
  | .size => native.size
  | .zeros => native.zeros
  | .current => native.current
  | .previous => native.previous
  | .degree => native.degree
  | .previousDegree => native.previousDegree
  | .shift => native.shift
  | .scale => native.scale
  | .correction => native.correction
  | .editsCount => native.editsCount

def evaluateBinary : Binary α β γ → α → β → γ
  | .plus => native.plus
  | .minus => native.minus
  | .le => native.le
  | .natEq => native.natEq
  | .add => native.add
  | .multiply => native.multiply
  | .divide => native.divide
  | .get => native.get
  | .editValue => native.editValue

def evaluate : Expr Native α → α
  | .var value => value
  | .constant c => evaluateConstant c
  | .unary op value => evaluateUnary op (evaluate value)
  | .binary op a b => evaluateBinary op (evaluate a) (evaluate b)
  | .localValue hint value body => native.bind hint (evaluate value) (fun x => evaluate (body x))
  | .branch guard yes no => native.branch (evaluate guard) (evaluate yes) (evaluate no)
  | .optional hint value empty body =>
    native.optional hint (evaluate value) (evaluate empty) (fun x => evaluate (body x))
  | .bytes n body => native.bytes (evaluate n) (fun i => evaluate (body i))
  | .fold kind n start step =>
    native.fold kind (evaluate n) (evaluate start) (fun i value => evaluate (step i value))
  | .location cur prev degree prevDegree shift scale =>
    native.locatorState (evaluate cur) (evaluate prev) (evaluate degree)
      (evaluate prevDegree) (evaluate shift) (evaluate scale)
  | .scan n budget probe => native.scan (evaluate n) (evaluate budget) (fun i => evaluate (probe i))

def syndromeTerm (V : Type → Type) (block : V Bytes) (count : V Nat) : Expr V Bytes :=
  syndromeBytes (lower V) (.var block) (.var count)

def locatorTerm (V : Type → Type) (syndromes : V Bytes) : Expr V (Option Bytes) :=
  locatorBytes (lower V) (.var syndromes)

def repairTerm (V : Type → Type) (block : V Bytes) (parity : V Nat) : Expr V (Option Bytes) :=
  repairedBytes (lower V) (.var block) (.var parity)

inductive RepairExit (V : Type → Type)
  | reject
  | commit (bytes : V Bytes)

structure RepairEntry (V : Type → Type) where
  corrected : Expr V (Option Bytes)
  exit : Option (V Bytes) → RepairExit V

def repairEntry (V : Type → Type) (block : V Bytes) (parity : V Nat) : RepairEntry V where
  corrected := repairTerm V block parity
  exit := fun corrected => corrected.elim .reject .commit

/-- Model the observable result of the in-place wrapper. An oversized
copy would throw, represented by `none` instead of a Boolean return. -/
def evaluateEntry (input : Bytes) (entry : RepairEntry Native) : Option (Bool × Bytes) :=
  match entry.exit (evaluate entry.corrected) with
  | .reject => some (false, input)
  | .commit bytes =>
    if bytes.length ≤ input.length then some (true, bytes ++ input.drop bytes.length)
    else none

theorem lowering_preserves_syndromes (block : Bytes) (p : Nat) :
    evaluate (syndromeTerm Native block p) = syndromeBytes native block p := by
  rfl

theorem lowering_preserves_locator (s : Bytes) :
    evaluate (locatorTerm Native s) = locatorBytes native s := by
  rfl

theorem lowering_preserves_repair (block : Bytes) (p : Nat) :
    evaluate (repairTerm Native block p) = repairedBytes native block p := by
  rfl

theorem target_refines (block : Bytes) (p : Nat) (size : block.length ≤ 255) :
    evaluate (repairTerm Native block p) = repairModel block p := by
  rw [lowering_preserves_repair, Refinement.repair_refines block p size]

theorem target_corrects (received original : Bytes) (p : Nat)
    (sameLength : received.length = original.length) (size : received.length ≤ 255)
    (codeword : ∀ k < p, syndrome k original = 0)
    (radius : (symbolErrors received original).length ≤ p / 2) :
    evaluate (repairTerm Native received p) = some original := by
  rw [target_refines received p size]
  exact repair_model_recovers received original p sameLength size codeword radius

theorem target_result_length (input out : Bytes) (p : Nat)
    (success : evaluate (repairTerm Native input p) = some out) :
    out.length = input.length := by
  rw [lowering_preserves_repair] at success
  exact Refinement.repair_result_length input out p success

theorem repair_entry_effect (input : Bytes) (p : Nat) :
    evaluateEntry input (repairEntry Native input p) =
      some (Refinement.repairEffect input p) := by
  have lowering := lowering_preserves_repair input p
  unfold evaluateEntry repairEntry Refinement.repairEffect
  dsimp only
  rw [← lowering]
  cases h : evaluate (repairTerm Native input p) with
  | none => rfl
  | some out =>
    have length := target_result_length input out p h
    simp [length]

theorem repair_entry_refines (input : Bytes) (p : Nat) (size : input.length ≤ 255) :
    evaluateEntry input (repairEntry Native input p) =
      some (match repairModel input p with
        | none => (false, input)
        | some out => (true, out)) := by
  rw [repair_entry_effect, Refinement.repair_effect_refines input p size]
  rfl

theorem repair_entry_corrects (received original : Bytes) (p : Nat)
    (sameLength : received.length = original.length) (size : received.length ≤ 255)
    (codeword : ∀ k < p, syndrome k original = 0)
    (radius : (symbolErrors received original).length ≤ p / 2) :
    evaluateEntry received (repairEntry Native received p) = some (true, original) := by
  rw [repair_entry_refines received p size,
    repair_model_recovers received original p sameLength size codeword radius]

end QR.ReedSolomon.Target
