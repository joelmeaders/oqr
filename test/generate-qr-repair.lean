import «reed-solomon.target»
import Lean.Data.Json

open QR.ReedSolomon.Program (Bytes FoldValue Native)
open QR.ReedSolomon.Target

namespace QR.RepairSource

abbrev Document := Nat → String
abbrev Name (_ : Type) := String

private def text (value : String) : Document := fun _ => value

private def call (name : String) (args : List Document) (depth : Nat) : String :=
  name ++ "(" ++ String.intercalate ", " (args.map (· depth)) ++ ")"

private def binary (op : String) (a b : Document) : Document :=
  fun depth => "(" ++ a depth ++ " " ++ op ++ " " ++ b depth ++ ")"

private def line (depth : Nat) : String := "\n" ++ String.ofList (List.replicate (depth * 2 + 2) ' ')

private def ternary (guard yes no : Document) : Document :=
  fun depth => "(" ++ guard depth ++ line depth ++ "? " ++ yes depth ++ line depth ++ ": " ++ no depth ++ ")"

private def localValue (name : String) (value : Document) (body : String → Document) : Document :=
  fun depth =>
    let key := name ++ toString depth
    "((" ++ key ++ ") =>" ++ line (depth + 1) ++ body key (depth + 1) ++ ")(" ++ value depth ++ ")"

private def access (slot : String) (value : Document) : Document :=
  fun depth => "(" ++ value depth ++ ")." ++ slot

private def foldType : FoldValue α → String
  | .byte => "number"
  | .locator => "LocatorBuffer | null"

private def renderConstant : Constant α → Document
  | .natural n => text (toString n)
  | .zero => text "0"
  | .one => text "1"
  | .none => text "null"
  | .missing => text "undefined"
  | .badDerivative => text "null"

private def renderUnary : Unary α β → Document → Document
  | .some => id
  | .even => fun i => binary "===" (binary "%" i (text "2")) (text "0")
  | .power => fun i => call "powerOfTwo" [i]
  | .isZero => fun a => binary "===" a (text "0")
  | .size => access "length"
  | .zeros => fun a depth => a depth ++ ".every(byte => byte === 0)"
  | .current => access "current"
  | .previous => access "previous"
  | .degree => access "degree"
  | .previousDegree => access "previousDegree"
  | .shift => access "shift"
  | .scale => access "scale"
  | .correction => id
  | .editsCount => fun a => call "countEdits" [a]

private def renderBinary : Binary α β γ → Document → Document → Document
  | .plus => binary "+"
  | .minus => fun a b => call "Math.max" [text "0", binary "-" a b]
  | .le => binary "<="
  | .natEq => binary "==="
  | .add => binary "^"
  | .multiply => fun a b => call "multiply" [a, b]
  | .divide => fun a b => call "divide" [a, b]
  | .get => fun a i depth => "(" ++ a depth ++ ")[" ++ i depth ++ "]"
  | .editValue => fun a i depth => "((" ++ a depth ++ ")[" ++ i depth ++ "] ?? 0)"

private def renderExpr : Expr Name α → Document
  | .var name => text name
  | .constant c => renderConstant c
  | .unary op value => renderUnary op (renderExpr value)
  | .binary op a b => renderBinary op (renderExpr a) (renderExpr b)
  | .localValue hint value body =>
    localValue hint (renderExpr value) fun key => renderExpr (body key)
  | .branch guard yes no => ternary (renderExpr guard) (renderExpr yes) (renderExpr no)
  | .optional hint value empty body =>
    localValue hint (renderExpr value) fun key =>
      ternary (binary "===" (text key) (text "null")) (renderExpr empty) (renderExpr (body key))
  | .bytes count body => fun depth =>
    let key := "i" ++ toString depth
    "bytes(" ++ renderExpr count depth ++ ", " ++ key ++ " =>" ++ line (depth + 1) ++
      renderExpr (body key) (depth + 1) ++ ")"
  | .fold kind n initial step => fun depth =>
    let i := "i" ++ toString depth
    let state := "acc" ++ toString depth
    "fold<" ++ foldType kind ++ ">(" ++ renderExpr n depth ++ ", " ++ renderExpr initial depth ++ ", (" ++
      i ++ ", " ++ state ++ ") =>" ++ line (depth + 1) ++ renderExpr (step i state) (depth + 1) ++ ")"
  | .location current previous degree previousDegree shift scale => fun depth =>
    "({ current: " ++ renderExpr current depth ++ ", previous: " ++ renderExpr previous depth ++
      ", degree: " ++ renderExpr degree depth ++ ", previousDegree: " ++ renderExpr previousDegree depth ++
      ", shift: " ++ renderExpr shift depth ++ ", scale: " ++ renderExpr scale depth ++ " })"
  | .scan n budget probe => fun depth =>
    let i := "i" ++ toString depth
    "scan(" ++ renderExpr n depth ++ ", " ++ renderExpr budget depth ++ ", " ++ i ++ " => " ++
      renderExpr (probe i) (depth + 1) ++ ")"

private def prelude : String := "// Generated from src/reed-solomon.program.lean by test/generate-qr-repair.lean.
import { divide, multiply, powerOfTwo } from \"./qr-field.js\";

interface LocatorBuffer {
  current: Uint8Array;
  previous: Uint8Array;
  degree: number;
  previousDegree: number;
  shift: number;
  scale: number;
}

function bytes(length: number, compute: (i: number) => number): Uint8Array {
  return Uint8Array.from({ length }, (_, i) => compute(i));
}

function fold<T>(length: number, state: T, step: (i: number, state: T) => T): T {
  for (let i = 0; i < length; ++i) state = step(i, state);
  return state;
}

function scan(
  length: number, budget: number, probe: (i: number) => number | null | undefined,
): (number | undefined)[] | null {
  const edits = new Array<number | undefined>(length).fill(undefined);
  for (let i = 0; i < length && budget > 0; ++i) {
    const value = probe(i);
    if (value === null) return null;
    if (value !== undefined) {
      edits[i] = value;
      --budget;
    }
  }
  return edits;
}

function countEdits(edits: (number | undefined)[]): number {
  let count = 0;
  for (const edit of edits) if (edit !== undefined) ++count;
  return count;
}"

private def entry (signature : String) (expression : Document) : String :=
  signature ++ " {\n  return " ++ expression 0 ++ ";\n}"

private def renderExit (block : String) : RepairExit Name → String
  | .reject => "return false;"
  | .commit bytes => block ++ ".set(" ++ bytes ++ ");\n  return true;"

private def renderRepair : String :=
  let program := repairEntry Name "block" "parity"
  entry "function correctedBlock(block: Uint8Array, parity: number): Uint8Array | null"
    (renderExpr program.corrected) ++
    "\n\n/** Repairs one QR block of at most 255 bytes in place. */
export function repair(block: Uint8Array, parity: number): boolean {
  const corrected = correctedBlock(block, parity);
  if (corrected === null) " ++ renderExit "block" (program.exit none) ++
  "\n  " ++ renderExit "block" (program.exit (some "corrected")) ++ "\n}"

def render : String :=
  String.intercalate "\n\n" [
    prelude,
    entry "export function syndromes(block: Uint8Array, count: number): Uint8Array"
      (renderExpr (syndromeTerm Name "block" "count")),
    entry "export function locator(s: Uint8Array): Uint8Array | null"
      (renderExpr (locatorTerm Name "s")),
    renderRepair
  ]

open Lean

private def replay : IO Unit := do
  let stdin ← IO.getStdin
  let source ← stdin.readToEnd
  let rows : List (Nat × List Nat) ←
    IO.ofExcept (Json.parse source >>= fromJson?)
  let outcomes : List (Option (Bool × List Nat)) := rows.map fun (parity, bytes) =>
    let block := bytes.map fun a => QR.GF256.Element.mk (BitVec.ofNat 8 a)
    let result : Option (Bool × Bytes) := evaluateEntry block (repairEntry Native block parity)
    result.map fun (accepted, out) =>
      (accepted, out.map fun x => (QR.GF256.Element.byte x).toNat)
  IO.println (toJson outcomes).compress

end QR.RepairSource

def main (args : List String) : IO Unit :=
  match args with
  | [] => IO.println QR.RepairSource.render
  | ["--replay"] => QR.RepairSource.replay
  | _ => throw (IO.userError "Expected --replay or no arguments")
