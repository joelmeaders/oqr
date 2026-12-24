// Return the only nearest format within three bit errors, or -1 for a tie or no match.
//@ ensures \result >= -1 && \result < distances.length
//@ ensures forall(k, 0 <= k && k < distances.length ==> (\result === k <==> (distances[k] < 4 && forall(j, 0 <= j && j < distances.length && j !== k ==> distances[k] < distances[j]))))
export function closestFormat(distances: number[]): number {
  let closest = -1;
  let best = 4;
  for (let i = 0; i < distances.length; i++) {
    //@ invariant 0 <= i && i <= distances.length
    //@ invariant -1 <= closest && closest < i
    //@ invariant best <= 4
    //@ invariant forall(k, 0 <= k && k < i ==> best <= distances[k])
    //@ invariant best < 4 ==> exists(k, 0 <= k && k < i && distances[k] === best)
    //@ invariant forall(k, 0 <= k && k < i ==> (closest === k <==> (distances[k] < 4 && forall(j, 0 <= j && j < i && j !== k ==> distances[k] < distances[j]))))
    //@ decreases (distances.length - i).toNat
    const errors = distances[i];
    if (errors < best) {
      best = errors;
      closest = i;
    } else if (errors === best) {
      closest = -1;
    }
  }
  return closest;
}
