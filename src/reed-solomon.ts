// QR symbols use GF(256) with primitive element 2 and polynomial x^8+x^4+x^3+x^2+1.
const power = new Uint8Array(510);
const log = new Uint8Array(256);
for (let i = 0, x = 1; i < 255; i++) {
  power[i] = power[i + 255] = x;
  log[x] = i;
  x <<= 1;
  if (x >= 256) x ^= 0x11d;
}

function multiply(a: number, b: number): number {
  return a && b ? power[log[a] + log[b]] : 0;
}

function syndromes(block: Uint8Array, count: number): Uint8Array {
  const result = new Uint8Array(count);
  for (let i = 0; i < count; i++) {
    let value = 0;
    for (let j = 0; j < block.length; j++) {
      value = multiply(value, power[i]) ^ block[j];
    }
    result[i] = value;
  }
  return result;
}

// Berlekamp–Massey. Coefficients are in order of increasing degree.
function locator(s: Uint8Array): Uint8Array | null {
  let previous = Uint8Array.of(1);
  const current = new Uint8Array(s.length + 1);
  current[0] = 1;
  let degree = 0;
  let shift = 1;
  let scale = 1;
  for (let n = 0; n < s.length; n++, shift++) {
    let discrepancy = s[n];
    for (let i = 1; i <= degree; i++) {
      discrepancy ^= multiply(current[i], s[n - i]);
    }
    if (!discrepancy) continue;

    const grow = 2 * degree <= n;
    const snapshot = grow ? current.slice(0, degree + 1) : undefined;
    const factor = power[255 + log[discrepancy] - log[scale]];
    for (let i = 0; i < previous.length; i++) {
      current[i + shift] ^= multiply(factor, previous[i]);
    }
    if (snapshot) {
      degree = n + 1 - degree;
      if (2 * degree > s.length) return null;
      previous = snapshot;
      scale = discrepancy;
      shift = 0;
    }
  }
  return current.subarray(0, degree + 1);
}

function evaluate(coefficients: Uint8Array, x: number): number {
  let value = 0;
  for (let i = coefficients.length - 1; i >= 0; i--) {
    value = multiply(value, x) ^ coefficients[i];
  }
  return value;
}

/** Repairs one interleaved QR block in place. Never accept an unverified correction. */
export function repair(block: Uint8Array, parity: number): boolean {
  const s = syndromes(block, parity);
  if (!s.some(Boolean)) return true;
  const polynomial = locator(s);
  if (!polynomial) return false;

  // Forney's evaluator is the low part of the syndrome × locator product.
  const degree = polynomial.length - 1;
  const evaluator = new Uint8Array(degree);
  const derivative = new Uint8Array(degree);
  for (let i = 0; i < degree; i++) {
    for (let j = 0; j <= i; j++) evaluator[i] ^= multiply(s[i - j], polynomial[j]);
    if (i % 2 === 0) derivative[i] = polynomial[i + 1];
  }

  let roots = 0;
  for (let i = 0; i < block.length && roots < degree; i++) {
    const inverse = power[255 - i];
    if (evaluate(polynomial, inverse)) continue;
    const denominator = evaluate(derivative, inverse);
    if (!denominator) return false;
    const numerator = multiply(power[i], evaluate(evaluator, inverse));
    block[block.length - i - 1] ^= multiply(numerator, power[255 - log[denominator]]);
    roots++;
  }
  return roots === degree && !syndromes(block, parity).some(Boolean);
}
