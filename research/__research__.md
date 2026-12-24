# Reproducing oQR verification

[Scope and examples](../plans/__plan__.md) · [Verification script](../test/verify.sh) · [CI](../.github/workflows/verify.yml)

Use Linux or a checkout inside WSL, with Node 24.22.3, pnpm 12.21.0 and [PDD Kit 0.0.13](https://github.com/githubnext/pdd-kit/releases/tag/0.0.13) on `PATH`. The workflow pins the installer. The verification tools are development dependencies and stay out of the published package.

```sh
pnpm install --frozen-lockfile
pdd-kit tool lemmascript install
pdd-kit tool tla install
pnpm verify
```

Run the tool installers from the repository root. The LemmaScript installer connects Lake to the pinned dependencies in `.lake/package-overrides.json`. Keep that machine-specific file local. The [toolchain](../lean-toolchain) pins Lean.

## Proof strategy

**Decoder.** LemmaScript translates the annotated TypeScript functions into `*.types.lean` and `*.def.lean`. Edit the TypeScript and the handwritten `*.proof.lean` files. Verification compares fresh translations with the working tree and rejects unsupported expressions or stale files. After changing a contract or implementation, run `eval "$(pdd-kit tool env)"` and regenerate the affected files with a command such as `lsc gen --backend=lean src/layout.ts`. Regenerate client tests that import a changed contract too.

- [Layout](../src/layout.proof.lean) proves the mask rules, including the quotient form of mask 4. An inverse recovers the block and offset from any transmitted position. This establishes both coverage and uniqueness for equal and mixed block lengths. The alignment proof checks each loop iteration and the possible spacings for all 40 versions.
- [Format](../src/format.proof.lean) maintains a statement about every processed prefix. The candidate is the unique qualifying minimum, or −1 when none exists. The remaining length decreases.
- [Luminance](../src/luminance.proof.lean) proves byte bounds and the two inequalities defining the floor of the alpha composite. It also proves that the integral threshold classifies every byte exactly as the chosen midpoint would. [Segments](../src/segments.proof.lean) proves the count widths, both Shift JIS ranges and the continuation count for every ECI prefix byte.
- The trust check builds the proofs and audits their dependencies. The [client examples](../test/layout.test.ts) use imported contracts. The gate checks the corresponding implementations and tries the same calls with intentionally wrong answers.

Lean treats TypeScript `number` inputs as integers. Callers must supply dense arrays and respect the declared ranges. The proofs assume standard JavaScript built-ins and exact integer arithmetic within the safe range. The translator and TypeScript compiler remain trusted.

The [compiled-code tests](../test/contracts.test.mjs) compare the decoder with the `qrcode` encoder or a separate calculation. They check 250,632 mask and coordinate combinations and 220,728 byte positions across 160 block layouts. Each layout gets one damage pattern at the correction limit of every block. Color tests cover all opaque RGB triples and every gray and alpha pair. The [grid tests](../test/grid.test.mjs) try every 15-bit format word with identical copies and selected conflicts between copies.

**Geometry.** The [exact-arithmetic theorem](../src/sample.proof.lean) bounds the affine projection weight at every point of the symbol by its corner minimum. The sampler uses that corner check before dividing and checks the coordinates used to read pixels. The [image tests](../test/image.test.mjs) compare all four decoded corners against independently transformed coordinates for synthetic tilted, rotated and inverted symbols. The finder search, floating-point fit and achievable corner accuracy remain empirical.

**Error correction.** The [Lean field](../src/qr-field.lean) defines byte addition as XOR and multiplication as a carryless product reduced by the QR polynomial. Kernel-checked enumeration proves that the generator visits all 255 nonzero bytes and gives the inverse logarithms. The table-index theorems prove multiplication and division, including a zero numerator and a nonzero divisor. The verification gate audits the theorems' axioms and regenerates the [production tables](../src/qr-field-tables.ts) for a byte-for-byte comparison.

The compiled [repair path](../src/reed-solomon.ts) uses those tables for every field product, quotient and generator power. The [concrete syndrome theorem](../src/reed-solomon.proof.lean) proves that the Horner fold computes the codeword moments in transmission order. If two equal-length blocks of up to 255 bytes have equal first `p` syndromes, where `p` is the parity count, and differ in at most `p` positions, they agree. The [runtime checks](../test/reed-solomon.test.mjs) compare the shipped lookup functions with independent polynomial arithmetic for every byte pair. They exercise the actual syndrome loop at every position and QR root, and check restoration of data and parity at the correction limit for all 98 QR block shapes. The public grid tests recover a full 17-byte payload after 6,630 single-byte changes and 2,600 distinct three-position patterns in one version 1-L block.

### Berlekamp–Massey and Forney

The [recovery theorem](../src/reed-solomon.recovery.lean) starts with an original block whose first `p` syndromes vanish and an equal-length received block of at most 255 symbols. If at most `floor(p / 2)` symbols differ, the model returns the entire original block and passes the final syndrome check.

The [locator proof](../src/reed-solomon.locator.lean) models the two coefficient buffers with polynomials. Their spans bound the highest occupied slots, and the saved discrepancy and shift locate the next correction. The state invariant proves that the current recurrence holds over each processed prefix. A discrepancy gives a lower bound on any alternative recurrence for the longer prefix. Comparing with the true error recurrence shows that the early span rejection cannot fire on correctable input. The shared program retains the old immutable buffer on growth, reads through the saved span, and constructs the next buffer from the shifted update.

The [Forney proof](../src/reed-solomon.forney.lean) identifies the final normalized locator with the product of the true error factors. It proves that the evaluator buffer is the low part of the syndrome–locator product and that the alternating derivative slots are the formal derivative in characteristic two. At every error position the derivative is nonzero and the quotient is the exact error value. The recovery proof checks the power-table inverse, visits positions from the end of the transmitted block, and shows that the root-count exit leaves no errors unvisited.

### Production refinement

The [shared repair program](../src/reed-solomon.program.lean) defines the algorithm using typed operations for field arithmetic, buffers, iteration and branches. The [TypeScript target](../src/reed-solomon.target.lean) lowers those operations into a typed expression tree. Lean proves that evaluating the tree preserves the syndrome, locator and repair results of the shared program. The theorem `target_refines` composes that proof with the [native refinement](../src/reed-solomon.refinement.lean) and equates target evaluation with the polynomial model on blocks of up to 255 symbols. The TypeScript generator prints the expression tree and the entry point's commit and reject actions from the same typed program.

The theorem `repair_entry_refines` proves the observable effect. Rejection returns `false` with the received bytes intact. Success returns `true` and replaces the entire block. The length lemma rules out an oversized copy and proves there is no leftover suffix. The theorem `repair_entry_corrects` gives a successful return and the original data and parity bytes within the correction radius.

Use `pnpm verify` to audit the refinement and compare the generated module byte for byte with the shipped source. To regenerate the module in an environment with the pinned `lake` and `lean` on `PATH`, first run `lake build Decoder` and then run `lake env lean --run test/generate-qr-repair.lean` to stdout. The verifier compares the compiled `repair()` return value and final buffer with the Lean target evaluator on 156 blocks across all 13 QR parity counts. The [full-radius cancellation test](../test/reed-solomon.test.mjs) checks the exact locator and every repaired byte after 15 errors with 14 leading zero syndromes.

Two independent reviews checked the final entry point against the generated wrapper and ran `lake env lean` on the target proof with the pinned toolchain. Both checks exited successfully. The reviews found no counterexample within the decoder's QR input assumptions.

The text printer, emitted JavaScript helpers, TypeScript compiler and standard JavaScript runtime are trusted to preserve the target semantics. The copy model assumes standard `Uint8Array.set` on an ordinary, stable byte buffer. The shipped claim applies to valid QR parity counts up to 30. The reads use indices bounded by the syndrome, buffer-span and block-length invariants. The generated entry point copies the bytes back only after the final syndrome check. Beyond the correction radius the algorithm can return a different valid codeword.

**Payloads.** The public grid tests check ECI across mixed segments, unsupported assignments, incomplete UTF-8, and truncation at each ECI field using valid parity for every input.

**Camera.** TLC explores all reachable states for up to [five starts](../src/Scanner.model/MCScanner.cfg) and checks [specific two-start races](../src/Scanner.model/ScannerSpots.tla). [Deliberately bad responses](../src/Scanner.model/BadResponses.tla) check that the properties reject a leaked stream, a silent failure and other invalid outcomes. Requests may resolve in any order or remain pending. The model assumes fresh streams, effective frame cancellation, nonthrowing cleanup and atomic handlers between awaits. It places no bound on repeated pauses or stops. It makes no promise that permission or playback eventually succeeds.

The [replay](../src/Scanner.model/crosscheck/Replay.tla) checks observable effects after each event against the compiled scanner using controlled media promises, tracks and callbacks. It includes nine fixed traces and 100 generated traces with up to four starts by default. To repeat the larger comparison after `pnpm verify`, run

```sh
PDD_SEED=oqr-final PDD_CASES=1000 node src/Scanner.model/crosscheck/replay.mjs
```

TLC reached 238,735 states in the five-start configuration and 463 in the two-start configuration. The larger replay agreed on all 1,009 traces. Those counts describe the current model and seed. A change to the model can change the counts.

## Where the evidence stops

The integer proofs do not establish that every image or grid decodes correctly. Computing neighborhood extrema, finder search, the floating-point projection, reserved-module selection, BCH distances, the payload parser and character decoding still rely on tests. Typed-array mutation, bitwise operators and floating-point geometry fall outside the checked TypeScript translations. The ECI proof covers field length. Assignment assembly, bit cursor updates and text decoding remain outside that proof.

The camera model abstracts pixel content, hardware, timing, duplicate suppression and user callbacks. Its replay samples behaviors of the real class. Use `pnpm test:browser` with Playwright browsers installed for browser integration. The browser suite tests a superseded playback failure, preserves an unrelated preview, and injects a capture failure into a native video frame path to check cleanup before the error callback. Physical devices, actual permission prompts and native track loss remain outside that browser test. Enumeration and constructor validation are outside the lifecycle proof.
