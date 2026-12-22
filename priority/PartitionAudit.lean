import PartitionJoined

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for key in [`Nr.Cr.DF.s, `Nr.Cr.ke.x, `check_planar, `Minimum657.erdos_davies_657,
      `Minimum657.Scope.core_via_prior, `Minimum657.Scope.many_via_prior] do
    if env.contains key then throwError "Unexpected full solution dependency {key}"
  logInfo "The earlier planar result and its two derived implications are absent."


#print Erdos657.Geometry.Bands.IslandGap
#print Erdos657.Velocity.Flux.DenseDegree
#print Erdos657.Velocity.Flux.PivotBound

#check Erdos657.Geometry.Shells.separated_disks
#check Erdos657.Geometry.Shells.isolated_in
#check Erdos657.Geometry.IslandForce.rank_bound
#check Erdos657.Geometry.IslandForce.length_family
#check Erdos657.Geometry.Tree.embedded_depth
#check Erdos657.Geometry.Tree.projection_choice
#check Erdos657.Velocity.Flux.orbit_degree
#check Erdos657.Velocity.Flux.sparse_degrees
#check Erdos657.Velocity.Flux.planar_of_pivot
#check Erdos657.Finite.minimum_from_dense_degrees
#check Erdos657.Finite.minimum_from_one_pivot

#print axioms Erdos657.Geometry.Tree.signal_factor
#print axioms Erdos657.Geometry.Tree.signal_change
#print axioms Erdos657.Geometry.Tree.wedge_change
#print axioms Erdos657.Geometry.Tree.angular_control
#print axioms Erdos657.Geometry.Tree.Transverse.single
#print axioms Erdos657.Geometry.Tree.chain_or_color
#print axioms Erdos657.Geometry.Tree.heavy_color
#print axioms Erdos657.Geometry.Tree.vector_chain
#print axioms Erdos657.Geometry.Tree.chord_span
#print axioms Erdos657.Geometry.Tree.projection_alternative
#print axioms Erdos657.Geometry.Tree.Transverse.detect
#print axioms Erdos657.Geometry.Tree.projection_choice
#print axioms Erdos657.Geometry.Tree.projected_difference
#print axioms Erdos657.Geometry.Tree.scalar_difference
#print axioms Erdos657.Geometry.Tree.visible_shadow
#print axioms Erdos657.Geometry.Tree.envelope_error
#print axioms Erdos657.Geometry.Tree.envelope_visibility
#print axioms Erdos657.Geometry.IslandForce.Family.restrict
#print axioms Erdos657.Geometry.IslandForce.Family.count
#print axioms Erdos657.Geometry.IslandForce.Family.mass
#print axioms Erdos657.Geometry.IslandForce.total_budget
#print axioms Erdos657.Geometry.Tree.Cuts.target_tie
#print axioms Erdos657.Geometry.Tree.remains
#print axioms Erdos657.Geometry.Tree.respect_resolved
#print axioms Erdos657.Geometry.Tree.distortion_pos
#print axioms Erdos657.Geometry.Tree.Layout.precise
#print axioms Erdos657.Geometry.Tree.Layout.parents
#print axioms Erdos657.Geometry.Tree.Layout.small
#print axioms Erdos657.Geometry.Tree.Layout.drop
#print axioms Erdos657.Geometry.IslandForce.interval_target
#print axioms Erdos657.Geometry.IslandForce.target_rank
#print axioms Erdos657.Geometry.IslandForce.family_score
#print axioms Erdos657.Geometry.IslandForce.low_mass
#print axioms Erdos657.Geometry.IslandForce.linear_charge
#print axioms Erdos657.Geometry.IslandForce.joint_square
#print axioms Erdos657.Geometry.IslandForce.layer_lower
#print axioms Erdos657.Geometry.IslandForce.rank_bound
#print axioms Erdos657.Geometry.Tree.Layout.rank
#print axioms Erdos657.Geometry.IslandForce.length_family
#print axioms Erdos657.Geometry.Tree.visible_depth
#print axioms Erdos657.Geometry.Tree.embedded_depth
#print axioms Erdos657.Geometry.Shells.gap_zero
#print axioms Erdos657.Geometry.Shells.gap_comm
#print axioms Erdos657.Geometry.Shells.gap_triangle
#print axioms Erdos657.Geometry.Shells.gap_positive
#print axioms Erdos657.Geometry.Shells.gap_in_box
#print axioms Erdos657.Geometry.Shells.Window.recenter
#print axioms Erdos657.Geometry.Shells.ball_subset
#print axioms Erdos657.Geometry.Shells.ball_mono
#print axioms Erdos657.Geometry.Shells.covered_ball
#print axioms Erdos657.Geometry.Shells.heavy_center
#print axioms Erdos657.Geometry.Shells.satellite
#print axioms Erdos657.Geometry.Shells.chain_drop
#print axioms Erdos657.Geometry.Shells.scale_anti
#print axioms Erdos657.Geometry.Shells.scale_step
#print axioms Erdos657.Geometry.Shells.choose_ring
#print axioms Erdos657.Geometry.Shells.isolated
#print axioms Erdos657.Geometry.Shells.guard_net
#print axioms Erdos657.Geometry.Shells.many_shells
#print axioms Erdos657.Geometry.Shells.Banded.choose
#print axioms Erdos657.Geometry.Shells.thin_disk
#print axioms Erdos657.Geometry.Shells.chain_budget
#print axioms Erdos657.Geometry.Shells.budget_ring
#print axioms Erdos657.Geometry.Shells.isolated_in
#print axioms Erdos657.Geometry.Shells.cover_pieces
#print axioms Erdos657.Geometry.Shells.clear_gap
#print axioms Erdos657.Geometry.Shells.disjoint_cover
#print axioms Erdos657.Geometry.Shells.outer_gap
#print axioms Erdos657.Geometry.Shells.clustered
#print axioms Erdos657.Geometry.Shells.separated_disks
#print axioms Erdos657.Velocity.Flux.elim_degree
#print axioms Erdos657.Velocity.Flux.map_elim
#print axioms Erdos657.Velocity.Flux.elim_root
#print axioms Erdos657.Velocity.Flux.quart_of_zero
#print axioms Erdos657.Velocity.Flux.chord_eq
#print axioms Erdos657.Velocity.Flux.low_root
#print axioms Erdos657.Velocity.Flux.high_root
#print axioms Erdos657.Velocity.Flux.matching_roots
#print axioms Erdos657.Velocity.Flux.distinct_root
#print axioms Erdos657.Velocity.Flux.quartic_cap
#print axioms Erdos657.Velocity.Flux.different_quartic
#print axioms Erdos657.Velocity.Flux.repeated_quartics
#print axioms Erdos657.Velocity.Flux.Cost.join
#print axioms Erdos657.Velocity.Flux.memJoinLeft
#print axioms Erdos657.Velocity.Flux.memJoinRight
#print axioms Erdos657.Velocity.Flux.SmallValue.div
#print axioms Erdos657.Velocity.Flux.join_four
#print axioms Erdos657.Velocity.Flux.Cost.solve
#print axioms Erdos657.Velocity.Flux.SmallValue.poly
#print axioms Erdos657.Velocity.Flux.small_of_poly
#print axioms Erdos657.Velocity.Flux.eliminate_small
#print axioms Erdos657.Velocity.Flux.side_degree
#print axioms Erdos657.Velocity.Flux.side_small
#print axioms Erdos657.Velocity.Flux.pin_cost
#print axioms Erdos657.Velocity.Flux.all_edges
#print axioms Erdos657.Velocity.Flux.two_pins
#print axioms Erdos657.Velocity.Flux.controlled_size
#print axioms Erdos657.Velocity.Flux.sparse_degrees
#print axioms Erdos657.Velocity.Flux.planar_of_dense
#print axioms Erdos657.Velocity.Flux.pivot_count
#print axioms Erdos657.Velocity.Flux.dense_of_pivot
#print axioms Erdos657.Velocity.Flux.planar_of_pivot
#print axioms Erdos657.Velocity.Flux.complex_extension
#print axioms Erdos657.Velocity.Flux.orbit_degree
#print axioms Erdos657.Finite.minimum_from_dense_degrees
#print axioms Erdos657.Finite.minimum_from_one_pivot
