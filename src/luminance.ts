//@ type red nat
//@ type green nat
//@ type blue nat
//@ type alpha nat
//@ requires red <= 255 && green <= 255 && blue <= 255 && alpha <= 255
// Composite over white and round the weighted intensity down to a byte.
//@ ensures \result >= 0 && \result <= 255
//@ ensures alpha === 0 ==> \result === 255
//@ ensures alpha === 255 ==> \result === Math.floor((red + 2 * green + blue) / 4)
//@ ensures \result * 255 <= Math.floor((red + 2 * green + blue) / 4) * alpha + (255 - alpha) * 255
//@ ensures (\result + 1) * 255 > Math.floor((red + 2 * green + blue) / 4) * alpha + (255 - alpha) * 255
export function luminance(red: number, green: number, blue: number, alpha: number): number {
  const intensity = Math.floor((red + 2 * green + blue) / 4);
  if (alpha === 255) return intensity;
  return 255 - alpha + Math.floor(intensity * alpha / 255);
}

//@ type darkest nat
//@ type lightest nat
//@ type low nat
//@ type high nat
// Use the frame midpoint on low-contrast tiles and the local midpoint otherwise.
//@ requires darkest <= low && low <= high && high <= lightest && lightest <= 255
//@ requires lightest - darkest >= 8
//@ ensures darkest < \result && \result <= lightest
//@ ensures forall(pixel, 0 <= pixel && pixel <= 255 ==> (pixel < \result <==> (4 * (high - low) < lightest - darkest ? 2 * pixel < darkest + lightest : 2 * pixel < low + high)))
export function threshold(darkest: number, lightest: number, low: number, high: number): number {
  // Rounding up preserves a strict midpoint comparison on integer pixels.
  if (4 * (high - low) < lightest - darkest) return Math.floor((darkest + lightest + 1) / 2);
  return Math.floor((low + high + 1) / 2);
}
