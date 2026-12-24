import { logarithms, powers } from "./qr-field-tables.js";

// Inputs are QR bytes. A divisor must be nonzero.
export function multiply(a: number, b: number): number {
  return a && b ? powers[logarithms[a] + logarithms[b]] : 0;
}

export function divide(a: number, b: number): number {
  return a ? powers[255 + logarithms[a] - logarithms[b]] : 0;
}

// A duplicated period permits exponents 0 through 509 without a remainder.
export function powerOfTwo(exponent: number): number {
  return powers[exponent];
}
