import LemmaScript

namespace QR.Projection

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

private theorem scaled_min_le (s x low high : R)
    (hl : low ≤ x) (hh : x ≤ high) :
    min (low * s) (high * s) ≤ s * x := by
  rcases le_total 0 s with hs | hs
  · exact (min_le_left _ _).trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_right hl hs)
  · exact (min_le_right _ _).trans (by simpa [mul_comm] using mul_le_mul_of_nonpos_right hh hs)

/-- The corner minimum is a lower bound for the homogeneous weight anywhere on the symbol. -/
theorem weight_lower_bound (span low high x y g h : R)
    (hx : low ≤ x ∧ x ≤ high) (hy : low ≤ y ∧ y ≤ high) :
    span + min (low * g) (high * g) + min (low * h) (high * h)
      ≤ span + g * x + h * y := by
  exact add_le_add
    (add_le_add_right (scaled_min_le g x low high hx.1 hx.2) _)
    (scaled_min_le h y low high hy.1 hy.2)

end QR.Projection
