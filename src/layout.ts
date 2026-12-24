// A QR symbol has at most 177 rows and columns. Coordinates start at the top left.
//@ requires x >= 0 && x < 177 && y >= 0 && y < 177
//@ requires mask >= 0 && mask < 8
// The mask reverses exactly the data modules selected by the indicated QR pattern.
//@ ensures mask === 0 ==> (\result <==> (x + y) % 2 === 0)
//@ ensures mask === 1 ==> (\result <==> y % 2 === 0)
//@ ensures mask === 2 ==> (\result <==> x % 3 === 0)
//@ ensures mask === 3 ==> (\result <==> (x + y) % 3 === 0)
//@ ensures mask === 4 ==> (\result <==> (x % 6 < 3 <==> y % 4 < 2))
//@ ensures mask === 5 ==> (\result <==> (x * y) % 2 + (x * y) % 3 === 0)
//@ ensures mask === 6 ==> (\result <==> ((x * y) % 2 + (x * y) % 3) % 2 === 0)
//@ ensures mask === 7 ==> (\result <==> ((x * y) % 3 + (x + y) % 2) % 2 === 0)
export function masked(x: number, y: number, mask: number): boolean {
  if (mask === 0) return (x + y) % 2 === 0;
  if (mask === 1) return y % 2 === 0;
  if (mask === 2) return x % 3 === 0;
  if (mask === 3) return (x + y) % 3 === 0;
  // Mask 4 alternates 3-column by 2-row rectangles.
  if (mask === 4) return (x % 6 < 3) === (y % 4 < 2);
  if (mask === 5) return (x * y) % 6 === 0;
  if (mask === 6) return ((x * y) % 2 + (x * y) % 3) % 2 === 0;
  return ((x + y) % 2 + (x * y) % 3) % 2 === 0;
}

// Each block has common data bytes. Only the long blocks have an extra byte before parity.
//@ requires count >= 1 && count <= 81 && shortCount >= 1 && shortCount <= count
//@ requires block >= 0 && block < count && common >= 1 && common <= 255 && index >= 0 && index < 255
// Data columns visit each block in order and the last column skips the short blocks.
//@ ensures index < common ==> \result === index * count + block
//@ ensures index === common && block >= shortCount ==> \result === common * count + (block - shortCount)
// Parity starts after all data and visits every block in order.
//@ ensures index >= common + (block < shortCount ? 0 : 1) ==> \result === common * count + (count - shortCount) + (index - common - (block < shortCount ? 0 : 1)) * count + block
export function interleavedIndex(block: number, index: number, count: number, shortCount: number, common: number): number {
  if (index < common) return index * count + block;
  const column = block < shortCount ? index + 1 : index;
  return column * count + block - shortCount;
}

//@ type version nat
//@ requires version >= 1 && version <= 40
// Model 2 places the last center six modules from the outer edge.
//@ ensures version === 1 ==> \result.length === 0
//@ ensures version > 1 ==> \result.length === 2 + Math.floor(version / 7) && \result[0] === 6
//@ ensures forall(k, 1 <= k && k < \result.length ==> \result[k] === 10 + 4 * version - (\result.length - 1 - k) * (version === 32 ? 26 : 2 * Math.floor((2 * version + \result.length) / (\result.length - 1))))
//@ ensures forall(k, 1 <= k && k < \result.length ==> \result[k - 1] + 12 <= \result[k] && \result[k] <= \result[k - 1] + 28)
export function alignmentCenters(version: number): number[] {
  if (version === 1) return [];
  const intervals = 1 + Math.floor(version / 7);
  const last = 10 + 4 * version;
  // Choose the smallest even spacing that covers the span. Version 32 uses 26.
  let step = 12;
  while (step * intervals < 4 * version + 4) {
    //@ invariant 12 <= step && step % 2 === 0
    //@ invariant (step - 2) * intervals < 4 * version + 4
    //@ decreases (last - step).toNat
    step = step + 2;
  }
  const spacing = version === 32 ? 26 : step;
  const centers = [6];
  for (let i = 1; i <= intervals; i++) {
    //@ invariant 1 <= i && i <= intervals + 1
    //@ invariant centers.length === i && centers[0] === 6
    //@ invariant forall(k, 1 <= k && k < centers.length ==> centers[k] === last - (intervals - k) * spacing)
    //@ decreases (intervals + 1 - i).toNat
    // A typed local makes the translation use signed integer subtraction.
    let center: number = last - (intervals - i) * spacing;
    centers.push(center);
  }
  return centers;
}
