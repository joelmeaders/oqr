import «layout.test.def»

set_option velvet.semantics.termination "total"

prove_correct maskEdges by
  velvet_vcgen [maskEdges] with finish [Pure.maskEdges]

prove_correct extraColumn by
  velvet_vcgen [extraColumn] with expose_names
  simp only [Pure.extraColumn, decide_eq_true_eq]
  exact ⟨(interleavedIndex_spec 3 14 4 2 15 (by decide) (by decide)).1 (by decide),
         (interleavedIndex_spec 2 15 4 2 15 (by decide) (by decide)).2.1 rfl (by decide),
         (interleavedIndex_spec 0 15 4 2 15 (by decide) (by decide)).2.2 (by decide),
         (interleavedIndex_spec 2 16 4 2 15 (by decide) (by decide)).2.2 (by decide)⟩
