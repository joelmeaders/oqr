#!/usr/bin/env bash
set -euo pipefail

units=(src/format.ts src/layout.ts src/luminance.ts src/segments.ts test/layout.test.ts)

# The report regenerates in a scratch directory. It exits successfully even
# when a translation differs or contains an unsupported expression.
report=$(pdd-kit tool lemmascript report "${units[@]}") || { echo "$report" >&2; exit 1; }
if grep -E '^(PROBLEM|WARNING|UNFAITHFUL|DEFAULT|CLOSURE|SCOPE|MODULE STATE|ACCESSOR|MUTATION|UNION|DIFFERS|claimcheck gaps)' <<< "$report" >&2; then
  exit 1
fi
# A refused translation can still report no differences when it produced no files.
for success in '^lsc extract reads [1-9]' '^lsc gen --backend=lean wrote .*\.def\.lean' \
               '^The generated files are what the project holds' '^claimcheck --claims-only reports no gap'; do
  if [[ $(grep -cE "$success" <<< "$report") != ${#units[@]} ]]; then
    echo "$report" >&2
    exit 1
  fi
done
pdd-kit tool lemmascript trust "${units[@]}"

# The trust gate builds only modules attached to the translated TypeScript.
toolchain=$(<lean-toolchain)
version=${toolchain#leanprover/lean4:v}
tools=${PDD_KIT_TOOLS_HOME:-"$HOME/.pdd-kit/tools"}
lean_bin="$tools/lean/$version/toolchains/leanprover--lean4---v$version/bin"
lake="$lean_bin/lake"
proofs=$("$lake" build Decoder 2>&1) || { echo "$proofs" >&2; exit 1; }
if grep -E 'declaration uses .*sorry' <<< "$proofs" >&2; then
  exit 1
fi
"$lake" env "$lean_bin/lean" test/check-qr-field.lean
tables=$("$lake" env "$lean_bin/lean" --run test/generate-qr-field.lean) || { echo "$tables" >&2; exit 1; }
if ! cmp -s src/qr-field-tables.ts <<< "$tables"; then
  echo "src/qr-field-tables.ts differs from the checked QR field model." >&2
  exit 1
fi
repair=$("$lake" env "$lean_bin/lean" --run test/generate-qr-repair.lean) || { echo "$repair" >&2; exit 1; }
if ! cmp -s src/reed-solomon.ts <<< "$repair"; then
  echo "src/reed-solomon.ts differs from the checked QR repair program." >&2
  exit 1
fi
echo "Lean checked the QR repair target refinement. The shipped repair module and field tables match."
node test/qr-repair-replay.mjs "$lake" "$lean_bin/lean"

model=src/Scanner.model
for check in MCScanner ScannerSpots BadResponses; do
  pdd-kit tool tla tlc "$model/$check.tla" --config "$model/$check.cfg" -workers 4
done
node "$model/crosscheck/replay.mjs"
