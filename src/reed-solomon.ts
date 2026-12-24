// Generated from src/reed-solomon.program.lean by test/generate-qr-repair.lean.
import { divide, multiply, powerOfTwo } from "./qr-field.js";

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
}

export function syndromes(block: Uint8Array, count: number): Uint8Array {
  return bytes(count, i0 =>
    ((root1) =>
      fold<number>((block).length, 0, (i2, acc2) =>
        (multiply(acc2, root1) ^ (block)[i2])))(powerOfTwo(i0)));
}

export function locator(s: Uint8Array): Uint8Array | null {
  return ((state0) =>
    ((state0 === null)
    ? null
    : bytes(((state0).degree + 1), i1 =>
      ((state0).current)[i1])))(((initial0) =>
    fold<LocatorBuffer | null>((s).length, ({ current: initial0, previous: initial0, degree: 0, previousDegree: 0, shift: 1, scale: 1 }), (i1, acc1) =>
      ((state2) =>
        ((state2 === null)
        ? null
        : ((discrepancy3) =>
          ((shift4) =>
            ((discrepancy3 === 0)
            ? ({ current: (state2).current, previous: (state2).previous, degree: (state2).degree, previousDegree: (state2).previousDegree, shift: shift4, scale: (state2).scale })
            : ((updated5) =>
              ((((state2).degree + (state2).degree) <= i1)
              ? ((degree6) =>
                (((degree6 + degree6) <= (s).length)
                ? ({ current: updated5, previous: (state2).current, degree: degree6, previousDegree: (state2).degree, shift: 1, scale: discrepancy3 })
                : null))(Math.max(0, ((i1 + 1) - (state2).degree)))
              : ({ current: updated5, previous: (state2).previous, degree: (state2).degree, previousDegree: (state2).previousDegree, shift: shift4, scale: (state2).scale })))(bytes(((s).length + 1), i5 =>
              ((offset6) =>
                (((state2).current)[i5] ^ (((state2).shift <= i5)
                ? ((offset6 <= (state2).previousDegree)
                ? multiply(divide(discrepancy3, (state2).scale), ((state2).previous)[offset6])
                : 0)
                : 0)))(Math.max(0, (i5 - (state2).shift)))))))(((state2).shift + 1)))(fold<number>((state2).degree, (s)[i1], (i3, acc3) =>
          ((i4) =>
            (acc3 ^ multiply(((state2).current)[i4], (s)[Math.max(0, (i1 - i4))])))((i3 + 1))))))(acc1)))(bytes(((s).length + 1), i0 =>
    ((i0 === 0)
    ? 1
    : 0))));
}

function correctedBlock(block: Uint8Array, parity: number): Uint8Array | null {
  return ((syndromes0) =>
    (syndromes0.every(byte => byte === 0)
    ? block
    : ((polynomial1) =>
      ((polynomial1 === null)
      ? null
      : ((degree2) =>
        ((evaluator3) =>
          ((derivative4) =>
            ((edits5) =>
              ((edits5 === null)
              ? null
              : ((countEdits(edits5) === degree2)
              ? ((corrected6) =>
                (bytes(parity, i7 =>
                  ((root8) =>
                    fold<number>((corrected6).length, 0, (i9, acc9) =>
                      (multiply(acc9, root8) ^ (corrected6)[i9])))(powerOfTwo(i7))).every(byte => byte === 0)
                ? corrected6
                : null))(bytes((block).length, i6 =>
                ((block)[i6] ^ ((edits5)[Math.max(0, (Math.max(0, ((block).length - i6)) - 1))] ?? 0))))
              : null)))(scan((block).length, degree2, i5 => ((inverse6) =>
                ((fold<number>((polynomial1).length, 0, (i7, acc7) =>
                  (multiply(acc7, inverse6) ^ (polynomial1)[Math.max(0, (Math.max(0, ((polynomial1).length - i7)) - 1))])) === 0)
                ? ((denominator7) =>
                  ((denominator7 === 0)
                  ? null
                  : divide(multiply(powerOfTwo(i5), fold<number>((evaluator3).length, 0, (i8, acc8) =>
                    (multiply(acc8, inverse6) ^ (evaluator3)[Math.max(0, (Math.max(0, ((evaluator3).length - i8)) - 1))]))), denominator7)))(fold<number>((derivative4).length, 0, (i7, acc7) =>
                  (multiply(acc7, inverse6) ^ (derivative4)[Math.max(0, (Math.max(0, ((derivative4).length - i7)) - 1))])))
                : undefined))(powerOfTwo(Math.max(0, (255 - i5)))))))(bytes(degree2, i4 =>
            (((i4 % 2) === 0)
            ? (polynomial1)[(i4 + 1)]
            : 0))))(bytes(degree2, i3 =>
          fold<number>((i3 + 1), 0, (i4, acc4) =>
            (acc4 ^ multiply((syndromes0)[Math.max(0, (i3 - i4))], (polynomial1)[i4]))))))(Math.max(0, ((polynomial1).length - 1)))))(((state1) =>
      ((state1 === null)
      ? null
      : bytes(((state1).degree + 1), i2 =>
        ((state1).current)[i2])))(((initial1) =>
      fold<LocatorBuffer | null>((syndromes0).length, ({ current: initial1, previous: initial1, degree: 0, previousDegree: 0, shift: 1, scale: 1 }), (i2, acc2) =>
        ((state3) =>
          ((state3 === null)
          ? null
          : ((discrepancy4) =>
            ((shift5) =>
              ((discrepancy4 === 0)
              ? ({ current: (state3).current, previous: (state3).previous, degree: (state3).degree, previousDegree: (state3).previousDegree, shift: shift5, scale: (state3).scale })
              : ((updated6) =>
                ((((state3).degree + (state3).degree) <= i2)
                ? ((degree7) =>
                  (((degree7 + degree7) <= (syndromes0).length)
                  ? ({ current: updated6, previous: (state3).current, degree: degree7, previousDegree: (state3).degree, shift: 1, scale: discrepancy4 })
                  : null))(Math.max(0, ((i2 + 1) - (state3).degree)))
                : ({ current: updated6, previous: (state3).previous, degree: (state3).degree, previousDegree: (state3).previousDegree, shift: shift5, scale: (state3).scale })))(bytes(((syndromes0).length + 1), i6 =>
                ((offset7) =>
                  (((state3).current)[i6] ^ (((state3).shift <= i6)
                  ? ((offset7 <= (state3).previousDegree)
                  ? multiply(divide(discrepancy4, (state3).scale), ((state3).previous)[offset7])
                  : 0)
                  : 0)))(Math.max(0, (i6 - (state3).shift)))))))(((state3).shift + 1)))(fold<number>((state3).degree, (syndromes0)[i2], (i4, acc4) =>
            ((i5) =>
              (acc4 ^ multiply(((state3).current)[i5], (syndromes0)[Math.max(0, (i2 - i5))])))((i4 + 1))))))(acc2)))(bytes(((syndromes0).length + 1), i1 =>
      ((i1 === 0)
      ? 1
      : 0)))))))(bytes(parity, i0 =>
    ((root1) =>
      fold<number>((block).length, 0, (i2, acc2) =>
        (multiply(acc2, root1) ^ (block)[i2])))(powerOfTwo(i0))));
}

/** Repairs one QR block of at most 255 bytes in place. */
export function repair(block: Uint8Array, parity: number): boolean {
  const corrected = correctedBlock(block, parity);
  if (corrected === null) return false;
  block.set(corrected);
  return true;
}
