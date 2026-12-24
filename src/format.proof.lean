import «format.def»

set_option velvet.semantics.termination "total"

prove_correct closestFormat by
  velvet_vcgen [closestFormat] with (expose_names; try finish)
  all_goals omega
