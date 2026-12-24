# oQR verification scope

[Run the checks and read the proof boundaries](../research/__research__.md)

```text
QrScanner.start → camera → video frame ─┐
                                      ↓
                             decode(image) → grayscale → find and sample
                                                               ↓
                             decodeGrid(grid) ←────────────────┘
                                      ↓
                   format → data modules → blocks → segments
                                      ↓
                               payload or null
```

A caller with a sampled grid enters at `decodeGrid`. A successful image scan also returns four corners in image coordinates.

## Decoder

The contracts below apply to the integer calculations in the linked source files. The [public grid](../test/grid.test.mjs) and [image](../test/image.test.mjs) tests exercise their callers.

| Operation | Required behavior | Example |
| --- | --- | --- |
| [RGBA conversion](../src/luminance.ts) | Round the weighted intensity down, composite over white, then round down to a byte. | Transparent black becomes 255. A half-transparent green pixel `[0, 255, 0, 128]` becomes 190. |
| [Pixel classification](../src/luminance.ts) | For frame contrast of at least eight, use the frame midpoint if the local range is below a quarter of the frame range. Otherwise use the local midpoint. Only darker pixels count as dark. | For a frame spanning 0–240 and a neighborhood spanning 20–80, intensity 49 is dark and 50 is light. |
| [Format selection](../src/format.ts) | Accept the unique minimum distance at most three. A tie at the minimum or no qualifying value returns −1, which the caller maps to `null`. | Distances `[2, 2, 1]` select index 2. Distances `[3, 3]` and `[4]` fail. |
| [Alignment](../src/layout.ts) | Version 1 has no alignment centers. Later versions start at 6 and end six modules from the far edge. Adjacent centers are 12–28 modules apart. | Version 32 uses `[6, 34, 60, 86, 112, 138]`. |
| [Data mask](../src/layout.ts) | Reverse the selected QR pattern on data modules with zero-based column and row coordinates. | Mask 4 changes at column 3 and row 2. Crossing both boundaries restores the original decision. |
| [Block order](../src/layout.ts) | Every transmitted position belongs to exactly one block and byte offset. Long blocks receive their extra data byte before any parity. | In version 5-Q, offsets 60 and 61 go to the two long blocks. Parity begins at 62. |
| [Segment counts](../src/segments.ts) | Select the width for numeric, alphanumeric, byte or Kanji mode and versions 1–9, 10–26 or 27–40. | Byte mode changes from 8 to 16 bits at version 10. Kanji mode changes from 10 to 12 at version 27. |
| [Kanji unpacking](../src/segments.ts) | Unpack each 13-bit value into a Shift JIS row and column with the correct range offset. | Value 5952 starts the upper range at `0xe040`. |
| [ECI prefix](../src/segments.ts) | A leading 0, 10 or 110 selects zero, one or two more bytes. A leading 111 is reserved. | An ECI prefix of `0xc1` requires two continuation bytes. |

## Geometry and QR error correction

The [sampler](../src/sample.ts) rejects a projective fit whose weight is nonpositive at any symbol corner. It checks individual sample coordinates and returns only finite corners in source-pixel coordinates. The [Lean lemma](../src/sample.proof.lean) proves the corner minimum bounds the weight throughout the square in exact arithmetic.

QR uses GF(256) with generator byte `0x02` and reduction polynomial `0x11d`. The [Lean field](../src/qr-field.lean) proves the lookup formulas for multiplication and division and generates the tables [used by repair](../src/reed-solomon.ts).

Given a QR codeword with `p` parity bytes and at most 255 symbols, changing at most `floor(p / 2)` symbols must still allow the decoder to recover the entire original block, including parity. The [entry point theorem](../src/reed-solomon.target.lean) proves that evaluating the typed program used to generate the [production module](../src/reed-solomon.ts) gives the recovery model's Boolean result and final buffer. Rejection leaves the input block unchanged. The [public grid tests](../test/grid.test.mjs) exercise repair through format reading, extraction and payload parsing.

## Camera

The [model](../src/Scanner.model/Scanner.tla) describes one [scanner](../src/scanner.ts) and one preview. The [safety properties](../src/Scanner.model/ScannerSpec.tla) and [client properties](../src/Scanner.model/ScannerClients.tla) govern these events.

| Call or event | Required behavior |
| --- | --- |
| `start()` | Replace the previous session. After each event handler the scanner retains at most one live stream and one pending frame callback. Only the current request may attach a stream. |
| Late permission or playback reply | Settle a superseded start quietly. Stop any stream granted to it without disturbing the new preview. |
| `pause()` and `resume()` | Keep the preview, cancel decoding while paused and avoid duplicate callbacks on repeated resume. Resuming a stopped scanner leaves it stopped. |
| `stop()` | Release the owned stream, cancel the frame callback and preserve somebody else's preview. |
| Failure | Reject a current startup failure. A disconnected track or failed capture ends the session and reports a runtime error. |

For example, start twice, grant the second request, allow playback, then grant the first request. The first stream must be stopped. The second preview and its pending callback must survive. The [replay](../src/Scanner.model/crosscheck/replay.mjs) exercises this ordering against the compiled class.
