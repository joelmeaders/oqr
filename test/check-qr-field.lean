import «reed-solomon.target»

open Lean

run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for name in [``QR.GF256.instFieldElement, ``QR.GF256.qr_polynomial,
      ``QR.GF256.tableMul_eq, ``QR.GF256.tableDiv_eq,
      ``QR.ReedSolomon.syndrome_eq_moment, ``QR.ReedSolomon.qr_accepted_unique,
      ``QR.ReedSolomon.locator_never_rejects, ``QR.ReedSolomon.locator_discrepancy_loop,
      ``QR.ReedSolomon.locator_update_slots, ``QR.ReedSolomon.locator_buffer_bounds,
      ``QR.ReedSolomon.forney_evaluator_loop, ``QR.ReedSolomon.forney_derivative_coeff,
      ``QR.ReedSolomon.evaluate_occupied_buffer, ``QR.ReedSolomon.forney_derivative_buffer,
      ``QR.ReedSolomon.root_index_inverse,
      ``QR.ReedSolomon.repair_model_recovers, ``QR.ReedSolomon.Refinement.repair_refines,
      ``QR.ReedSolomon.Refinement.scan_primitive_refines,
      ``QR.ReedSolomon.Refinement.repair_effect_refines, ``QR.ReedSolomon.Refinement.repair_result_length,
      ``QR.ReedSolomon.Refinement.shipped_corrects,
      ``QR.ReedSolomon.Target.lowering_preserves_syndromes,
      ``QR.ReedSolomon.Target.lowering_preserves_locator,
      ``QR.ReedSolomon.Target.lowering_preserves_repair, ``QR.ReedSolomon.Target.target_refines,
      ``QR.ReedSolomon.Target.target_corrects, ``QR.ReedSolomon.Target.target_result_length,
      ``QR.ReedSolomon.Target.repair_entry_effect, ``QR.ReedSolomon.Target.repair_entry_refines,
      ``QR.ReedSolomon.Target.repair_entry_corrects] do
    for dependency in ← collectAxioms name do
      unless allowed.contains dependency do
        throwError "{name} depends on an additional axiom {dependency}"
