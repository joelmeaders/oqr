import «luminance.def»

set_option velvet.semantics.termination "total"

prove_correct luminance by
  velvet_vcgen [luminance] with (expose_names; try finish [Pure.luminance])
  have bound : (red + 2 * green + blue) / 4 ≤ 255 := by omega
  have := Nat.mul_le_mul_right alpha bound
  simp only [Pure.luminance]
  split <;> omega

prove_correct threshold by
  velvet_vcgen [threshold] with finish [Pure.threshold]
