import AffineJoined

/-! # Statements and dependency audit for the affine and geometric extensions -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for key in [`Nr.Cr.DF.s, `Nr.Cr.ke.x, `check_planar, `Minimum657.erdos_davies_657,
      `Minimum657.Scope.core_via_prior, `Minimum657.Scope.many_via_prior] do
    if env.contains key then throwError "Unexpected full solution dependency {key}"
  logInfo "The earlier planar result and its two derived implications are absent."

#check Erdos657.Affine.affine_field
#check Erdos657.Affine.dense_field
#check Erdos657.Affine.pin_field
#check Erdos657.Finite.minimum_from_pin
#check Erdos657.Finite.minimum_from_progress

#print Erdos657.Affine.fieldPairs
#print Erdos657.Finite.PinInput

#print axioms Erdos657.Geometry.Grid.source_bound
#print axioms Erdos657.Geometry.Grid.weight_square
#print axioms Erdos657.Geometry.Grid.charge_small
#print axioms Erdos657.Geometry.Grid.peak
#print axioms Erdos657.Geometry.Grid.charge_peak
#print axioms Erdos657.Geometry.Grid.rank_cap
#print axioms Erdos657.Geometry.Grid.small_rank
#print axioms Erdos657.Geometry.Grid.reach_bound
#print axioms Erdos657.Geometry.Grid.graph_step
#print axioms Erdos657.Geometry.Grid.graph_capture
#print axioms Erdos657.Geometry.Grid.rank_capture
#print axioms Erdos657.Geometry.Grid.tilt_bound
#print axioms Erdos657.Geometry.Grid.tilt_sign
#print axioms Erdos657.Geometry.Grid.reverse_stretch
#print axioms Erdos657.Geometry.Grid.direct_horizontal
#print axioms Erdos657.Geometry.Grid.reverse_coord
#print axioms Erdos657.Geometry.Grid.tube_stretch
#print axioms Erdos657.Geometry.Grid.direct_anchor
#print axioms Erdos657.Geometry.Tube.wedge_error
#print axioms Erdos657.Geometry.Tube.pinned_shift
#print axioms Erdos657.Geometry.Tube.cross_lower
#print axioms Erdos657.Geometry.Tube.tracks
#print axioms Erdos657.Geometry.Tube.sliding
#print axioms Erdos657.Geometry.Tube.cross_mark_size
#print axioms Erdos657.Geometry.Tube.cross_image
#print axioms Erdos657.Geometry.Tube.cross_double
#print axioms Erdos657.Geometry.Tube.cross_clump
#print axioms Erdos657.Geometry.Tube.cross_alternative
#print axioms Erdos657.Geometry.Tube.isle_comparisons
#print axioms Erdos657.Geometry.Tube.cross_fiber
#print axioms Erdos657.Geometry.Tube.cross_return
#print axioms Erdos657.Geometry.Tube.rectangle
#print axioms Erdos657.Geometry.Tube.isle_zoom
#print axioms Erdos657.Geometry.Tube.projection_clump
#print axioms Erdos657.Geometry.Tube.isle_diffuse
#print axioms Erdos657.Velocity.Flux.eval_sub
#print axioms Erdos657.Velocity.Flux.eval_smul
#print axioms Erdos657.Velocity.Flux.eval_sum
#print axioms Erdos657.Velocity.Flux.eval_edge
#print axioms Erdos657.Velocity.Flux.eval_load
#print axioms Erdos657.Velocity.Flux.eval_gauge
#print axioms Erdos657.Velocity.Flux.eval_sq
#print axioms Erdos657.Velocity.Flux.combine_bound
#print axioms Erdos657.Velocity.Flux.local_bound
#print axioms Erdos657.Velocity.Flux.projected_bound
#print axioms Erdos657.Velocity.Flux.Certificate.gap
#print axioms Erdos657.Velocity.Flux.velocity_of_certificates
#print axioms Erdos657.Velocity.Flux.power_nonneg
#print axioms Erdos657.Velocity.Flux.Step.control
#print axioms Erdos657.Velocity.Flux.Steps.control
#print axioms Erdos657.Velocity.Flux.Steps.bound
#print axioms Erdos657.Velocity.Flux.load_bound
#print axioms Erdos657.Velocity.Flux.total_bound
#print axioms Erdos657.Velocity.Flux.Decay.bound
#print axioms Erdos657.Velocity.Flux.Decay.gap
#print axioms Erdos657.Velocity.Flux.velocity_of_decay
#print axioms Erdos657.Velocity.Flux.power_sub
#print axioms Erdos657.Velocity.Flux.correct
#print axioms Erdos657.Velocity.Flux.corrected_step
#print axioms Erdos657.Velocity.Flux.progress_one
#print axioms Erdos657.Velocity.Flux.Progress.decay
#print axioms Erdos657.Velocity.Flux.decay_of_progress
#print axioms Erdos657.Velocity.Flux.velocity_of_progress
#print axioms Erdos657.Affine.enc_inj
#print axioms Erdos657.Affine.enc_sub
#print axioms Erdos657.Affine.free
#print axioms Erdos657.Affine.parallel
#print axioms Erdos657.Affine.triple
#print axioms Erdos657.Affine.quadratic
#print axioms Erdos657.Affine.axes_length
#print axioms Erdos657.Affine.expansion
#print axioms Erdos657.Affine.recover
#print axioms Erdos657.Affine.ratios
#print axioms Erdos657.Affine.frame_field
#print axioms Erdos657.Affine.transport
#print axioms Erdos657.Affine.area_divergence
#print axioms Erdos657.Affine.chart_areas
#print axioms Erdos657.Affine.chart_of_affine
#print axioms Erdos657.Affine.pins_chart
#print axioms Erdos657.Affine.flip
#print axioms Erdos657.Affine.popular
#print axioms Erdos657.Affine.popular_pins
#print axioms Erdos657.Affine.avoids
#print axioms Erdos657.Affine.off_line
#print axioms Erdos657.Affine.second
#print axioms Erdos657.Affine.affine_field
#print axioms Erdos657.Affine.sparse
#print axioms Erdos657.Affine.dense_field
#print axioms Erdos657.Affine.rich_pairs
#print axioms Erdos657.Affine.pin_field
#print axioms Erdos657.Finite.planar_from_pin
#print axioms Erdos657.Finite.minimum_from_pin
#print axioms Erdos657.Finite.minimum_from_progress
