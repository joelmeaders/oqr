import «segments.def»

set_option velvet.semantics.termination "total"

prove_correct countBits by
  velvet_vcgen [countBits] with finish [Pure.countBits]

prove_correct kanjiCode by
  velvet_vcgen [kanjiCode] with finish [Pure.kanjiCode]

prove_correct eciTailBytes by
  velvet_vcgen [eciTailBytes] with finish [Pure.eciTailBytes]
