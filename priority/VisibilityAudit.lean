import VisibilityJoined

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for key in [`Nr.Cr.DF.s, `Nr.Cr.ke.x, `check_planar, `Minimum657.erdos_davies_657,
      `Minimum657.Scope.core_via_prior, `Minimum657.Scope.many_via_prior] do
    if env.contains key then throwError "Unexpected full solution dependency {key}"
  logInfo "The earlier planar result and its two derived implications are absent."


#print Erdos657.Geometry.Shells.TangentGap
#print Erdos657.Velocity.Flux.ProjectionRich
#print Erdos657.Velocity.Flux.PredictablePair

#check Erdos657.Geometry.Shells.round_layout
#check Erdos657.Geometry.Shells.visible_disks
#check Erdos657.Geometry.Shells.forced_tangent
#check Erdos657.Geometry.Shells.tangent_pressure
#check Erdos657.Geometry.Shells.no_graph_without_tangent
#check Erdos657.Geometry.Shells.no_graph_clear
#check Erdos657.Geometry.Shells.islands_of_tangent
#check Erdos657.Finite.minimum_from_tangent_projections
#check Erdos657.Finite.minimum_from_tangent_predictions

#print axioms Erdos657.Geometry.Shells.NestedCuts.sibling_witness
#print axioms Erdos657.Geometry.Shells.NestedCuts.disk_gap
#print axioms Erdos657.Geometry.Shells.NestedCuts.common_disk
#print axioms Erdos657.Geometry.Shells.NestedCuts.radius_decay
#print axioms Erdos657.Geometry.Shells.NestedCuts.disk_refines
#print axioms Erdos657.Geometry.Shells.NestedCuts.path_iff_disk
#print axioms Erdos657.Geometry.Shells.NestedCuts.path_count
#print axioms Erdos657.Geometry.Shells.Rounding.short
#print axioms Erdos657.Geometry.Shells.Rounding.long
#print axioms Erdos657.Geometry.Shells.sideDisk_left
#print axioms Erdos657.Geometry.Shells.sideDisk_right
#print axioms Erdos657.Geometry.Shells.diskTag_left
#print axioms Erdos657.Geometry.Shells.diskTag_right
#print axioms Erdos657.Geometry.Shells.diskTag_cell_left
#print axioms Erdos657.Geometry.Shells.diskTag_cell_right
#print axioms Erdos657.Geometry.Shells.diskTag_count
#print axioms Erdos657.Geometry.Shells.label_count_le
#print axioms Erdos657.Geometry.Shells.cross_wide
#print axioms Erdos657.Geometry.Shells.NestedCuts.small_radius
#print axioms Erdos657.Geometry.Shells.NestedCuts.anti
#print axioms Erdos657.Geometry.Shells.combine_hierarchy
#print axioms Erdos657.Geometry.Shells.tag_anchor
#print axioms Erdos657.Geometry.Shells.Visibility.rounding
#print axioms Erdos657.Geometry.Shells.Rounding.iff_near
#print axioms Erdos657.Geometry.Shells.Rounding.disks
#print axioms Erdos657.Geometry.Shells.Rounding.term
#print axioms Erdos657.Geometry.Shells.Rounding.error
#print axioms Erdos657.Geometry.Shells.Rounding.resolution
#print axioms Erdos657.Geometry.Tree.layoutGap_base
#print axioms Erdos657.Geometry.Tree.layoutGap_one
#print axioms Erdos657.Geometry.Tree.clearRadius_exists
#print axioms Erdos657.Geometry.Tree.expanded_spec
#print axioms Erdos657.Geometry.Tree.expanded_mono
#print axioms Erdos657.Geometry.Tree.expanded_near
#print axioms Erdos657.Geometry.Tree.expanded_disk
#print axioms Erdos657.Geometry.Tree.expanded_metric
#print axioms Erdos657.Geometry.Tree.layout_expand
#print axioms Erdos657.Geometry.Tree.layout_choose
#print axioms Erdos657.Geometry.Shells.NestedCuts.disk_drop
#print axioms Erdos657.Geometry.Shells.NestedCuts.disk_mass
#print axioms Erdos657.Geometry.Shells.tagged_mass
#print axioms Erdos657.Geometry.Shells.layout_counts
#print axioms Erdos657.Geometry.Shells.layout_join
#print axioms Erdos657.Geometry.Shells.level_fits_room
#print axioms Erdos657.Geometry.Shells.layout_room
#print axioms Erdos657.Geometry.Shells.round_layout
#print axioms Erdos657.Geometry.Shells.choose_limits
#print axioms Erdos657.Geometry.Shells.population
#print axioms Erdos657.Geometry.Shells.paired_mass
#print axioms Erdos657.Geometry.Shells.visible_obstruction
#print axioms Erdos657.Geometry.Shells.parallel_disks
#print axioms Erdos657.Geometry.Shells.chord_near
#print axioms Erdos657.Geometry.Shells.span_across
#print axioms Erdos657.Geometry.Shells.projection_lower
#print axioms Erdos657.Geometry.Shells.projection_upper
#print axioms Erdos657.Geometry.Shells.span_union
#print axioms Erdos657.Geometry.Shells.Window.visible_bounds
#print axioms Erdos657.Geometry.Shells.view_control
#print axioms Erdos657.Geometry.Shells.view_scale
#print axioms Erdos657.Geometry.Shells.visible_cutoff
#print axioms Erdos657.Geometry.Shells.visible_disks
#print axioms Erdos657.Geometry.Shells.tangent_or_visible
#print axioms Erdos657.Geometry.Shells.Window.restrict_both
#print axioms Erdos657.Geometry.Shells.forced_tangent
#print axioms Erdos657.Geometry.Shells.Concentrated.mono
#print axioms Erdos657.Geometry.Shells.island_tangent
#print axioms Erdos657.Geometry.Shells.sparse_or_tangent
#print axioms Erdos657.Geometry.Shells.tangent_pressure
#print axioms Erdos657.Geometry.Shells.nested_of_tangent
#print axioms Erdos657.Geometry.Shells.islands_of_tangent
#print axioms Erdos657.Geometry.Shells.no_graph_without_tangent
#print axioms Erdos657.Geometry.Shells.no_graph_clear
#print axioms Erdos657.Geometry.Shells.span_vs_gap
#print axioms Erdos657.Geometry.Shells.visible_of_ratio
#print axioms Erdos657.Finite.minimum_from_tangent_projections
#print axioms Erdos657.Finite.minimum_from_tangent_predictions
