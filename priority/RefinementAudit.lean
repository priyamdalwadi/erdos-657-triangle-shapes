import RefinementJoined

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for key in [`Nr.Cr.DF.s, `Nr.Cr.ke.x, `check_planar, `Minimum657.erdos_davies_657,
      `Minimum657.Scope.core_via_prior, `Minimum657.Scope.many_via_prior] do
    if env.contains key then throwError "Unexpected full solution dependency {key}"
  logInfo "The earlier planar result and its two derived implications are absent."


#print Erdos657.Geometry.Bands.IslandGap
#print Erdos657.Velocity.Flux.PinBound

#check Erdos657.Geometry.Shells.two_shells
#check Erdos657.Geometry.Shells.joint_chunk
#check Erdos657.Geometry.Tree.geometric_tail
#check Erdos657.Geometry.Tree.shadow_tail
#check Erdos657.Geometry.IslandForce.family_forces
#check Erdos657.Geometry.IslandForce.visible_forces
#check Erdos657.Velocity.Flux.length_generation
#check Erdos657.Velocity.Flux.core_of_ratio
#check Erdos657.Finite.minimum_from_ratios
#check Erdos657.Geometry.Tree.complex_tail
#check Erdos657.Geometry.Tree.exists_projection
#check Erdos657.Geometry.IslandForce.extract_turns
#check Erdos657.Finite.minimum_from_two_pins

#print axioms Erdos657.Geometry.Tree.Cuts.frame
#print axioms Erdos657.Geometry.Tree.side_zero
#print axioms Erdos657.Geometry.Tree.side_mono
#print axioms Erdos657.Geometry.Tree.address_step
#print axioms Erdos657.Geometry.Tree.Frame.tiny
#print axioms Erdos657.Geometry.Tree.Frame.tag
#print axioms Erdos657.Geometry.Tree.Frame.cell_eq
#print axioms Erdos657.Geometry.Tree.index_mono
#print axioms Erdos657.Geometry.Tree.Frame.index_eq
#print axioms Erdos657.Geometry.Tree.Frame.index_lt
#print axioms Erdos657.Geometry.Tree.Ordered.neg
#print axioms Erdos657.Geometry.Tree.Sync.neg
#print axioms Erdos657.Geometry.Tree.rank_sum
#print axioms Erdos657.Geometry.Tree.rank_bracket
#print axioms Erdos657.Geometry.Tree.two_errors
#print axioms Erdos657.Geometry.Tree.double_charge
#print axioms Erdos657.Geometry.Tree.bracket_tail
#print axioms Erdos657.Geometry.Tree.Cuts.label_eq
#print axioms Erdos657.Geometry.Tree.Cuts.label_cell
#print axioms Erdos657.Geometry.Tree.Cuts.label_order
#print axioms Erdos657.Geometry.Tree.Cuts.label_tie
#print axioms Erdos657.Geometry.Tree.label_terminal
#print axioms Erdos657.Geometry.Tree.Cuts.label_count
#print axioms Erdos657.Geometry.Tree.Cuts.pull
#print axioms Erdos657.Geometry.Tree.Cuts.sync
#print axioms Erdos657.Geometry.Tree.Frame.predict
#print axioms Erdos657.Geometry.Tree.geometric_tail
#print axioms Erdos657.Geometry.Tree.thin_subset
#print axioms Erdos657.Geometry.Tree.lag_small
#print axioms Erdos657.Geometry.Tree.lag_sq
#print axioms Erdos657.Geometry.Tree.Precision.at_level
#print axioms Erdos657.Geometry.Tree.Shadow.stay
#print axioms Erdos657.Geometry.Tree.Shadow.precise
#print axioms Erdos657.Geometry.Tree.Shadow.move
#print axioms Erdos657.Geometry.Tree.shadow_tail
#print axioms Erdos657.Geometry.Tree.projected_gap
#print axioms Erdos657.Geometry.Tree.gap_error
#print axioms Erdos657.Geometry.Tree.near_shadow
#print axioms Erdos657.Geometry.Tree.MetricCuts.close
#print axioms Erdos657.Geometry.Tree.MetricCuts.band_eq
#print axioms Erdos657.Geometry.Tree.MetricCuts.scalar
#print axioms Erdos657.Geometry.Tree.exists_projection
#print axioms Erdos657.Geometry.Tree.complex_tail
#print axioms Erdos657.Geometry.IslandForce.collision_lower
#print axioms Erdos657.Geometry.IslandForce.collision_upper
#print axioms Erdos657.Geometry.IslandForce.block_spec
#print axioms Erdos657.Geometry.IslandForce.block_sub
#print axioms Erdos657.Geometry.IslandForce.block_matches
#print axioms Erdos657.Geometry.IslandForce.block_lower
#print axioms Erdos657.Geometry.IslandForce.richPart_spec
#print axioms Erdos657.Geometry.IslandForce.low_mult
#print axioms Erdos657.Geometry.IslandForce.sqrt_cost
#print axioms Erdos657.Geometry.IslandForce.localized_low
#print axioms Erdos657.Geometry.IslandForce.rich_lower
#print axioms Erdos657.Geometry.IslandForce.joint_bound
#print axioms Erdos657.Geometry.IslandForce.cut_count
#print axioms Erdos657.Geometry.IslandForce.cut_forces
#print axioms Erdos657.Geometry.IslandForce.chunk_filter
#print axioms Erdos657.Geometry.IslandForce.roundup
#print axioms Erdos657.Geometry.IslandForce.grouped_upper
#print axioms Erdos657.Geometry.IslandForce.asymmetric_upper
#print axioms Erdos657.Geometry.IslandForce.pairsOf_spec
#print axioms Erdos657.Geometry.IslandForce.pairsOf_sub
#print axioms Erdos657.Geometry.IslandForce.short_code
#print axioms Erdos657.Geometry.IslandForce.code_forces
#print axioms Erdos657.Geometry.IslandForce.rich_mono
#print axioms Erdos657.Geometry.IslandForce.cross_card
#print axioms Erdos657.Geometry.IslandForce.pairsOf_cross
#print axioms Erdos657.Geometry.IslandForce.pairsOf_equal
#print axioms Erdos657.Geometry.IslandForce.overlap_count
#print axioms Erdos657.Geometry.IslandForce.combine
#print axioms Erdos657.Geometry.IslandForce.family_forces
#print axioms Erdos657.Geometry.IslandForce.project_error
#print axioms Erdos657.Geometry.IslandForce.Visible.decodes
#print axioms Erdos657.Geometry.IslandForce.Decodes.realized_bound
#print axioms Erdos657.Geometry.IslandForce.visible_forces
#print axioms Erdos657.Geometry.IslandForce.cross_spec
#print axioms Erdos657.Geometry.IslandForce.cross_sub
#print axioms Erdos657.Geometry.IslandForce.motion_close
#print axioms Erdos657.Geometry.IslandForce.extract_turns
#print axioms Erdos657.Geometry.Shells.Window.reduce
#print axioms Erdos657.Geometry.Shells.reflect_x
#print axioms Erdos657.Geometry.Shells.reflect_y
#print axioms Erdos657.Geometry.Shells.reflect_box
#print axioms Erdos657.Geometry.Shells.Window.flip
#print axioms Erdos657.Geometry.Shells.chunk_of_dense
#print axioms Erdos657.Geometry.Shells.horizontal_chunk
#print axioms Erdos657.Geometry.Shells.min_prefix
#print axioms Erdos657.Geometry.Shells.max_prefix
#print axioms Erdos657.Geometry.Shells.joint_chunk
#print axioms Erdos657.Geometry.Shells.coded
#print axioms Erdos657.Geometry.Shells.pin_opposite
#print axioms Erdos657.Geometry.Shells.chart_pins
#print axioms Erdos657.Geometry.Shells.marked_width
#print axioms Erdos657.Geometry.Shells.pinned_slice
#print axioms Erdos657.Geometry.Shells.two_shells
#print axioms Erdos657.Geometry.Shells.shell
#print axioms Erdos657.Velocity.Flux.constant_fit
#print axioms Erdos657.Velocity.Flux.class_error
#print axioms Erdos657.Velocity.Flux.local_probe
#print axioms Erdos657.Velocity.Flux.sec_variation
#print axioms Erdos657.Velocity.Flux.sec_unique
#print axioms Erdos657.Velocity.Flux.cell_samples
#print axioms Erdos657.Velocity.Flux.union_code
#print axioms Erdos657.Velocity.Flux.coded_charts
#print axioms Erdos657.Velocity.Flux.relative_degree_fixed
#print axioms Erdos657.Velocity.Flux.relative_degree
#print axioms Erdos657.Velocity.Flux.refine_code
#print axioms Erdos657.Velocity.Flux.two_choices
#print axioms Erdos657.Velocity.Flux.fixed_lengths_mem
#print axioms Erdos657.Velocity.Flux.length_generation
#print axioms Erdos657.Velocity.Flux.degree_of_few
#print axioms Erdos657.Velocity.Flux.core_of_scalar
#print axioms Erdos657.Velocity.Flux.code_of_root
#print axioms Erdos657.Velocity.Flux.few_of_roots
#print axioms Erdos657.Velocity.Flux.scalar_of_ratio
#print axioms Erdos657.Velocity.Flux.core_of_ratio
#print axioms Erdos657.Velocity.Flux.scalar_of_pins
#print axioms Erdos657.Velocity.Flux.core_of_pins
#print axioms Erdos657.Finite.minimum_from_ratios
#print axioms Erdos657.Finite.minimum_from_two_pins
