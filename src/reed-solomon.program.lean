import «qr-field»

namespace QR.ReedSolomon.Program

open QR.GF256 (Element point)

abbrev Bytes := List Element
abbrev Edits := List (Option Element)

structure LocatorBuffer where
  current : Bytes
  previous : Bytes
  degree : Nat
  previousDegree : Nat
  shift : Nat
  scale : Element

inductive Probe
  | missing
  | badDerivative
  | correction (byte : Element)

inductive FoldValue : Type → Type
  | byte : FoldValue Element
  | locator : FoldValue (Option LocatorBuffer)

/-- Operations used by the repair program. The native interpretation below
defines their meaning, and the emitter renders the same program as TypeScript. -/
structure Backend (E : Type → Type u) where
  bind : {α β : Type} → String → E α → (E α → E β) → E β
  branch : {α : Type} → E Bool → E α → E α → E α
  some : {α : Type} → E α → E (Option α)
  none : {α : Type} → E (Option α)
  optional : {α β : Type} → String → E (Option α) → E β → (E α → E β) → E β
  natural : Nat → E Nat
  plus : E Nat → E Nat → E Nat
  minus : E Nat → E Nat → E Nat
  le : E Nat → E Nat → E Bool
  natEq : E Nat → E Nat → E Bool
  even : E Nat → E Bool
  zero : E Element
  one : E Element
  add : E Element → E Element → E Element
  multiply : E Element → E Element → E Element
  divide : E Element → E Element → E Element
  power : E Nat → E Element
  isZero : E Element → E Bool
  size : E Bytes → E Nat
  get : E Bytes → E Nat → E Element
  zeros : E Bytes → E Bool
  bytes : E Nat → (E Nat → E Element) → E Bytes
  fold : {α : Type} → FoldValue α → E Nat → E α → (E Nat → E α → E α) → E α
  locatorState : E Bytes → E Bytes → E Nat → E Nat → E Nat → E Element → E LocatorBuffer
  current : E LocatorBuffer → E Bytes
  previous : E LocatorBuffer → E Bytes
  degree : E LocatorBuffer → E Nat
  previousDegree : E LocatorBuffer → E Nat
  shift : E LocatorBuffer → E Nat
  scale : E LocatorBuffer → E Element
  missing : E Probe
  badDerivative : E Probe
  correction : E Element → E Probe
  scan : E Nat → E Nat → (E Nat → E Probe) → E (Option Edits)
  editsCount : E Edits → E Nat
  editValue : E Edits → E Nat → E Element

def bytes (n : Nat) (f : Nat → Element) : Bytes := (List.range n).map f
def get (values : Bytes) (i : Nat) : Element := values[i]?.getD 0

def fold {α : Type} (n : Nat) (initial : α) (step : Nat → α → α) : α :=
  (List.range n).foldl (fun state i => step i state) initial

def scanList (probe : Nat → Probe) (budget : Nat) : List Nat → Option Edits
  | [] => some []
  | i :: rest =>
    if budget = 0 then some (List.replicate (rest.length + 1) none)
    else
      match probe i with
      | .badDerivative => none
      | .missing => (scanList probe budget rest).map (none :: ·)
      | .correction value => (scanList probe (budget - 1) rest).map (some value :: ·)

/-- The emitted scan allocates slots once, then writes only at a root. -/
def scanWrites (probe : Nat → Probe) (budget : Nat) (edits : Edits) : List Nat → Option Edits
  | [] => some edits
  | i :: rest =>
    if budget = 0 then some edits
    else
      match probe i with
      | .badDerivative => none
      | .missing => scanWrites probe budget edits rest
      | .correction value => scanWrites probe (budget - 1) (edits.set i (some value)) rest

abbrev Native (α : Type) := α

def native : Backend Native where
  bind := fun _ v body => body v
  branch := fun guard yes no => if guard then yes else no
  some := Option.some
  none := Option.none
  optional := fun _ option no yes => option.elim no yes
  natural := id
  plus := Nat.add
  minus := Nat.sub
  le := fun a b => decide (a ≤ b)
  natEq := fun a b => decide (a = b)
  even := fun i => decide (i % 2 = 0)
  zero := 0
  one := 1
  add := (· + ·)
  multiply := (· * ·)
  divide := (· / ·)
  power := point
  isZero := fun a => decide (a = 0)
  size := List.length
  get := get
  zeros := fun values => values.all (fun a => decide (a = 0))
  bytes := bytes
  fold := fun _ => fold
  locatorState := LocatorBuffer.mk
  current := LocatorBuffer.current
  previous := LocatorBuffer.previous
  degree := LocatorBuffer.degree
  previousDegree := LocatorBuffer.previousDegree
  shift := LocatorBuffer.shift
  scale := LocatorBuffer.scale
  missing := Probe.missing
  badDerivative := Probe.badDerivative
  correction := Probe.correction
  scan := fun length budget probe =>
    scanWrites probe budget (List.replicate length none) (List.range length)
  editsCount := fun edits => edits.countP Option.isSome
  editValue := fun edits i => (edits[i]?.getD none).getD 0

variable {E : Type → Type u} (b : Backend E)

def syndromeBytes (block : E Bytes) (count : E Nat) : E Bytes :=
  b.bytes count fun k =>
    b.bind "root" (b.power k) fun root =>
      b.fold .byte (b.size block) b.zero fun i value =>
        b.add (b.multiply value root) (b.get block i)

def horner (polynomial : E Bytes) (x : E Element) : E Element :=
  b.fold .byte (b.size polynomial) b.zero fun i value =>
    b.add (b.multiply value x)
      (b.get polynomial (b.minus (b.minus (b.size polynomial) i) (b.natural 1)))

def discrepancy (s : E Bytes) (n : E Nat) (state : E LocatorBuffer) : E Element :=
  b.fold .byte (b.degree state) (b.get s n) fun j value =>
    b.bind "i" (b.plus j (b.natural 1)) fun i =>
      b.add value (b.multiply (b.get (b.current state) i) (b.get s (b.minus n i)))

def shiftedBytes (s : E Bytes) (state : E LocatorBuffer) (amount : E Element) : E Bytes :=
  b.bytes (b.plus (b.size s) (b.natural 1)) fun i =>
    b.bind "offset" (b.minus i (b.shift state)) fun offset =>
      b.add (b.get (b.current state) i)
        (b.branch (b.le (b.shift state) i)
          (b.branch (b.le offset (b.previousDegree state))
            (b.multiply amount (b.get (b.previous state) offset)) b.zero)
          b.zero)

def locatorIteration (s : E Bytes) (n : E Nat) (state : E LocatorBuffer) :
    E (Option LocatorBuffer) :=
  b.bind "discrepancy" (discrepancy b s n state) fun d =>
    b.bind "shift" (b.plus (b.shift state) (b.natural 1)) fun shift =>
      let keep := fun current =>
        b.some (b.locatorState current (b.previous state) (b.degree state)
          (b.previousDegree state) shift (b.scale state))
      b.branch (b.isZero d) (keep (b.current state))
        (b.bind "updated" (shiftedBytes b s state (b.divide d (b.scale state))) fun updated =>
          b.branch (b.le (b.plus (b.degree state) (b.degree state)) n)
            (b.bind "degree" (b.minus (b.plus n (b.natural 1)) (b.degree state)) fun degree =>
              b.branch (b.le (b.plus degree degree) (b.size s))
                (b.some (b.locatorState updated (b.current state) degree (b.degree state)
                  (b.natural 1) d))
                b.none)
            (keep updated))

def locatorStateBytes (s : E Bytes) (processed : E Nat) : E (Option LocatorBuffer) :=
  b.bind "initial" (b.bytes (b.plus (b.size s) (b.natural 1)) fun i =>
    b.branch (b.natEq i (b.natural 0)) b.one b.zero) fun initial =>
    b.fold .locator processed
      (b.some (b.locatorState initial initial (b.natural 0) (b.natural 0) (b.natural 1) b.one))
      fun n option =>
        b.optional "state" option b.none (locatorIteration b s n)

def locatorBytes (s : E Bytes) : E (Option Bytes) :=
  b.optional "state" (locatorStateBytes b s (b.size s)) b.none fun state =>
    b.some (b.bytes (b.plus (b.degree state) (b.natural 1)) (b.get (b.current state)))

def evaluatorBytes (s polynomial : E Bytes) (degree : E Nat) : E Bytes :=
  b.bytes degree fun i =>
    b.fold .byte (b.plus i (b.natural 1)) b.zero fun j value =>
      b.add value (b.multiply (b.get s (b.minus i j)) (b.get polynomial j))

def derivativeBytes (polynomial : E Bytes) (degree : E Nat) : E Bytes :=
  b.bytes degree fun i =>
    b.branch (b.even i) (b.get polynomial (b.plus i (b.natural 1))) b.zero

def probeAt (polynomial evaluator derivative : E Bytes) (i : E Nat) : E Probe :=
  b.bind "inverse" (b.power (b.minus (b.natural 255) i)) fun inverse =>
    b.branch (b.isZero (horner b polynomial inverse))
      (b.bind "denominator" (horner b derivative inverse) fun denominator =>
        b.branch (b.isZero denominator) b.badDerivative
          (b.correction (b.divide (b.multiply (b.power i) (horner b evaluator inverse)) denominator)))
      b.missing

def applyEdits (block : E Bytes) (edits : E Edits) : E Bytes :=
  b.bytes (b.size block) fun i =>
    b.add (b.get block i)
      (b.editValue edits (b.minus (b.minus (b.size block) i) (b.natural 1)))

def correctFromLocator (block s polynomial : E Bytes) (parity : E Nat) : E (Option Bytes) :=
  b.bind "degree" (b.minus (b.size polynomial) (b.natural 1)) fun degree =>
    b.bind "evaluator" (evaluatorBytes b s polynomial degree) fun evaluator =>
      b.bind "derivative" (derivativeBytes b polynomial degree) fun derivative =>
        b.optional "edits" (b.scan (b.size block) degree (probeAt b polynomial evaluator derivative))
          b.none fun edits =>
            b.branch (b.natEq (b.editsCount edits) degree)
              (b.bind "corrected" (applyEdits b block edits) fun corrected =>
                b.branch (b.zeros (syndromeBytes b corrected parity)) (b.some corrected) b.none)
              b.none

def repairedBytes (block : E Bytes) (parity : E Nat) : E (Option Bytes) :=
  b.bind "syndromes" (syndromeBytes b block parity) fun s =>
    b.branch (b.zeros s) (b.some block)
      (b.optional "polynomial" (locatorBytes b s) b.none fun polynomial =>
        correctFromLocator b block s polynomial parity)

end QR.ReedSolomon.Program
