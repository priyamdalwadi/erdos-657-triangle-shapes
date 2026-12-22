import HierarchyJoined

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for key in [`Nr.Cr.DF.s, `Nr.Cr.ke.x, `check_planar, `Minimum657.erdos_davies_657,
      `Minimum657.Scope.core_via_prior, `Minimum657.Scope.many_via_prior] do
    if env.contains key then throwError "Unexpected full solution dependency {key}"
  logInfo "The earlier planar result and its two derived implications are absent."


#print Erdos657.Geometry.Shells.NestedGap
#print Erdos657.Velocity.Flux.ProjectionRich
#print Erdos657.Velocity.Flux.PredictablePair

#check Erdos657.Geometry.Shells.simultaneous_drop
#check Erdos657.Geometry.Shells.typical_scale
#check Erdos657.Geometry.Shells.adaptive_pair
#check Erdos657.Geometry.Shells.layer_selection
#check Erdos657.Geometry.Shells.islands_of_layers
#check Erdos657.Geometry.IslandForce.Bin.pin_rank
#check Erdos657.Geometry.Tree.Transverse.pinned_detect
#check Erdos657.Geometry.IslandForce.Bin.pinned_entropy
#check Erdos657.Geometry.IslandForce.Bin.entropy_detect
#check Erdos657.Velocity.Flux.separated_scales
#check Erdos657.Velocity.Flux.prediction_recovery
#check Erdos657.Velocity.Flux.planar_of_projections
#check Erdos657.Velocity.Flux.sparse_offsets
#check Erdos657.Finite.minimum_from_projections
#check Erdos657.Finite.minimum_from_predictions
#check Erdos657.Geometry.Shells.islands_of_nested
#check Erdos657.Geometry.Shells.NestedCuts.ties

#print axioms Erdos657.Geometry.Tree.lossFactor_pos
#print axioms Erdos657.Geometry.Tree.weighted_projection
#print axioms Erdos657.Geometry.IslandForce.Bin.Pre.down
#print axioms Erdos657.Geometry.IslandForce.Bin.Plan.ancestor
#print axioms Erdos657.Geometry.IslandForce.Bin.Pre.change
#print axioms Erdos657.Geometry.IslandForce.Bin.Strict.unique
#print axioms Erdos657.Geometry.IslandForce.Bin.Strict.label
#print axioms Erdos657.Geometry.IslandForce.Bin.Strict.cell_iff
#print axioms Erdos657.Geometry.IslandForce.Bin.order_mono
#print axioms Erdos657.Geometry.IslandForce.Bin.Strict.seen_iff
#print axioms Erdos657.Geometry.IslandForce.Bin.Strict.order_le
#print axioms Erdos657.Geometry.IslandForce.Bin.Strict.ordered
#print axioms Erdos657.Geometry.IslandForce.Bin.Strict.sync
#print axioms Erdos657.Geometry.IslandForce.Bin.Pre.prefix_iff
#print axioms Erdos657.Geometry.IslandForce.Bin.Strict.predict_eq
#print axioms Erdos657.Geometry.IslandForce.Bin.local_bracket
#print axioms Erdos657.Geometry.IslandForce.Bin.bin_rank
#print axioms Erdos657.Geometry.IslandForce.Bin.one_cross
#print axioms Erdos657.Geometry.IslandForce.Bin.one_bad
#print axioms Erdos657.Geometry.IslandForce.Bin.bucket_width
#print axioms Erdos657.Geometry.IslandForce.Bin.shifts_pos
#print axioms Erdos657.Geometry.IslandForce.Bin.many_offsets
#print axioms Erdos657.Geometry.IslandForce.Bin.choose_offset
#print axioms Erdos657.Geometry.IslandForce.Bin.measure_rank
#print axioms Erdos657.Geometry.IslandForce.Bin.Target.close
#print axioms Erdos657.Geometry.IslandForce.Bin.Target.separated
#print axioms Erdos657.Geometry.IslandForce.Bin.target_rank
#print axioms Erdos657.Geometry.IslandForce.Bin.pin_error
#print axioms Erdos657.Geometry.IslandForce.Bin.sees_pin
#print axioms Erdos657.Geometry.IslandForce.Bin.pin_rank
#print axioms Erdos657.Geometry.Tree.Transverse.pinned_detect
#print axioms Erdos657.Geometry.Shells.empty_annulus
#print axioms Erdos657.Geometry.Shells.mergeScale_pos
#print axioms Erdos657.Geometry.Shells.mergeScale_small
#print axioms Erdos657.Geometry.Shells.merge_bound
#print axioms Erdos657.Geometry.Shells.Window.exchange
#print axioms Erdos657.Geometry.Shells.both_disks
#print axioms Erdos657.Geometry.Shells.tube_pair
#print axioms Erdos657.Geometry.Shells.tube_islands
#print axioms Erdos657.Geometry.Shells.reach_pos
#print axioms Erdos657.Geometry.Shells.reach_le
#print axioms Erdos657.Geometry.Shells.le_reach
#print axioms Erdos657.Geometry.Shells.local_mass
#print axioms Erdos657.Geometry.Shells.reach_lipschitz
#print axioms Erdos657.Geometry.Shells.heavy_reach
#print axioms Erdos657.Geometry.Shells.guard_centers
#print axioms Erdos657.Geometry.Shells.guard_merge_at
#print axioms Erdos657.Geometry.Shells.guard_merge
#print axioms Erdos657.Geometry.IslandForce.Bin.factor_pos
#print axioms Erdos657.Geometry.IslandForce.Bin.log_factor
#print axioms Erdos657.Geometry.IslandForce.Bin.toll_nonneg
#print axioms Erdos657.Geometry.IslandForce.Bin.credit_step
#print axioms Erdos657.Geometry.IslandForce.Bin.credit_bound
#print axioms Erdos657.Geometry.IslandForce.Bin.bill
#print axioms Erdos657.Geometry.IslandForce.Bin.disjoint_sum
#print axioms Erdos657.Geometry.IslandForce.Bin.target_count
#print axioms Erdos657.Geometry.IslandForce.Bin.Split.disj
#print axioms Erdos657.Geometry.IslandForce.Bin.Split.source_count
#print axioms Erdos657.Geometry.IslandForce.Bin.Split.find_cut
#print axioms Erdos657.Geometry.IslandForce.Bin.sum_by_label
#print axioms Erdos657.Geometry.IslandForce.Bin.Split.node
#print axioms Erdos657.Geometry.IslandForce.Bin.mem_pool
#print axioms Erdos657.Geometry.IslandForce.Bin.Cuts.pool_eq
#print axioms Erdos657.Geometry.IslandForce.Bin.Cuts.next_eq
#print axioms Erdos657.Geometry.IslandForce.Bin.cell_inside
#print axioms Erdos657.Geometry.IslandForce.Bin.Run.split
#print axioms Erdos657.Geometry.IslandForce.Bin.sum_partition
#print axioms Erdos657.Geometry.IslandForce.Bin.Pre.prefix_pool
#print axioms Erdos657.Geometry.IslandForce.Bin.Run.layer
#print axioms Erdos657.Geometry.IslandForce.Bin.high_count
#print axioms Erdos657.Geometry.IslandForce.Bin.low_count
#print axioms Erdos657.Geometry.IslandForce.Bin.high_sum
#print axioms Erdos657.Geometry.IslandForce.Bin.Cuts.low_sum
#print axioms Erdos657.Geometry.IslandForce.Bin.Cuts.gain_sum
#print axioms Erdos657.Geometry.IslandForce.Bin.Run.nonneg
#print axioms Erdos657.Geometry.IslandForce.Bin.Run.initial
#print axioms Erdos657.Geometry.IslandForce.Bin.Run.total
#print axioms Erdos657.Geometry.IslandForce.Bin.Cuts.no_harm
#print axioms Erdos657.Geometry.IslandForce.Bin.Cuts.profit_le
#print axioms Erdos657.Geometry.IslandForce.Bin.Cuts.lower
#print axioms Erdos657.Geometry.IslandForce.Bin.Family.sum_pairs
#print axioms Erdos657.Geometry.IslandForce.Bin.account
#print axioms Erdos657.Geometry.IslandForce.Bin.Cuts.info_min
#print axioms Erdos657.Geometry.IslandForce.Bin.Cuts.budget_le
#print axioms Erdos657.Geometry.IslandForce.Bin.Cuts.weight_nn
#print axioms Erdos657.Geometry.IslandForce.Bin.Cuts.mask_le
#print axioms Erdos657.Geometry.IslandForce.Bin.offsets_pos
#print axioms Erdos657.Geometry.IslandForce.Bin.many_saved
#print axioms Erdos657.Geometry.IslandForce.Bin.save_offset
#print axioms Erdos657.Geometry.IslandForce.Bin.weighted_measure
#print axioms Erdos657.Geometry.IslandForce.Bin.PartialTarget.close
#print axioms Erdos657.Geometry.IslandForce.Bin.PartialTarget.separated
#print axioms Erdos657.Geometry.IslandForce.Bin.entropy_bound
#print axioms Erdos657.Geometry.IslandForce.Bin.pinned_entropy
#print axioms Erdos657.Geometry.IslandForce.Bin.entropy_detect
#print axioms Erdos657.Geometry.Shells.paths_pos
#print axioms Erdos657.Geometry.Shells.stamp_zero
#print axioms Erdos657.Geometry.Shells.stamp_eq
#print axioms Erdos657.Geometry.Shells.stamp_refines
#print axioms Erdos657.Geometry.Shells.stamp_count
#print axioms Erdos657.Geometry.Shells.path_zero
#print axioms Erdos657.Geometry.Shells.path_eq
#print axioms Erdos657.Geometry.Shells.path_prev
#print axioms Erdos657.Geometry.Shells.path_refines
#print axioms Erdos657.Geometry.Shells.path_child
#print axioms Erdos657.Geometry.Shells.path_parent
#print axioms Erdos657.Geometry.Shells.prune_cost
#print axioms Erdos657.Geometry.Shells.prune_preserves
#print axioms Erdos657.Geometry.Shells.prune_levels
#print axioms Erdos657.Geometry.Shells.common_core
#print axioms Erdos657.Geometry.Shells.retained_mass
#print axioms Erdos657.Geometry.Shells.prefix_core
#print axioms Erdos657.Geometry.Shells.small_child
#print axioms Erdos657.Geometry.Shells.retained_cell
#print axioms Erdos657.Geometry.Shells.selected_child
#print axioms Erdos657.Geometry.Shells.nested_cuts
#print axioms Erdos657.Geometry.Shells.nested_splits
#print axioms Erdos657.Geometry.Shells.NestedCuts.small
#print axioms Erdos657.Geometry.Shells.NestedCuts.close
#print axioms Erdos657.Geometry.Shells.NestedCuts.diameter
#print axioms Erdos657.Geometry.Shells.NestedCuts.sibling
#print axioms Erdos657.Geometry.Shells.NestedCuts.plan
#print axioms Erdos657.Geometry.Shells.readout_lt
#print axioms Erdos657.Geometry.Shells.NestedCuts.ties
#print axioms Erdos657.Geometry.Shells.simultaneous_drop
#print axioms Erdos657.Geometry.Shells.energy_in_unit
#print axioms Erdos657.Geometry.Shells.margin_pos
#print axioms Erdos657.Geometry.Shells.energy_drop
#print axioms Erdos657.Geometry.Shells.local_drop
#print axioms Erdos657.Geometry.Shells.typical_scale
#print axioms Erdos657.Geometry.Shells.antitone_minorant
#print axioms Erdos657.Geometry.Shells.reaches
#print axioms Erdos657.Geometry.Shells.adaptive_centers
#print axioms Erdos657.Geometry.Shells.islands_of_partitions
#print axioms Erdos657.Geometry.Shells.adaptive_disks
#print axioms Erdos657.Geometry.Shells.Split.weaken
#print axioms Erdos657.Geometry.Shells.adaptive_pair
#print axioms Erdos657.Geometry.Shells.room_succ
#print axioms Erdos657.Geometry.Shells.Layers.add
#print axioms Erdos657.Geometry.Shells.layer_selection
#print axioms Erdos657.Geometry.Shells.islands_of_layers
#print axioms Erdos657.Geometry.Shells.nest_one
#print axioms Erdos657.Geometry.Shells.nest_both
#print axioms Erdos657.Geometry.Shells.layers_of_nested
#print axioms Erdos657.Geometry.Shells.islands_of_nested
#print axioms Erdos657.Geometry.Shells.islands_of_adaptive
#print axioms Erdos657.Velocity.Flux.Sampling.blend_apply
#print axioms Erdos657.Velocity.Flux.Sampling.Mix.bound
#print axioms Erdos657.Velocity.Flux.Sampling.Mix.pick
#print axioms Erdos657.Velocity.Flux.Sampling.Mix.push
#print axioms Erdos657.Velocity.Flux.Sampling.energy_push
#print axioms Erdos657.Velocity.Flux.Sampling.energy_loss
#print axioms Erdos657.Velocity.Flux.Sampling.loss
#print axioms Erdos657.Velocity.Flux.Sampling.stable_mix
#print axioms Erdos657.Velocity.Flux.Sampling.flat_mix
#print axioms Erdos657.Velocity.Flux.Sampling.avoid
#print axioms Erdos657.Velocity.Flux.Sampling.moves_or_small
#print axioms Erdos657.Velocity.Flux.Sampling.moves_or_poly
#print axioms Erdos657.Velocity.Flux.Sampling.extend_list
#print axioms Erdos657.Velocity.Flux.Sampling.separated
#print axioms Erdos657.Velocity.Flux.realLength_pos
#print axioms Erdos657.Velocity.Flux.relative_eq
#print axioms Erdos657.Velocity.Flux.relative_small
#print axioms Erdos657.Velocity.Flux.off_bound
#print axioms Erdos657.Velocity.Flux.exceptional_bound
#print axioms Erdos657.Velocity.Flux.separated_quotients
#print axioms Erdos657.Velocity.Flux.dispersed
#print axioms Erdos657.Velocity.Flux.proportional_le
#print axioms Erdos657.Velocity.Flux.separated_scales
#print axioms Erdos657.Velocity.Flux.planar_of_proportional
#print axioms Erdos657.Velocity.Flux.image_len
#print axioms Erdos657.Velocity.Flux.image_eq
#print axioms Erdos657.Velocity.Flux.image_ne
#print axioms Erdos657.Velocity.Flux.no_skew
#print axioms Erdos657.Velocity.Flux.NoSkew.spans
#print axioms Erdos657.Velocity.Flux.affine_len
#print axioms Erdos657.Velocity.Flux.affine_scale
#print axioms Erdos657.Velocity.Flux.PinTest.large_left
#print axioms Erdos657.Velocity.Flux.PinTest.large_right
#print axioms Erdos657.Velocity.Flux.PinTest.rich_three
#print axioms Erdos657.Velocity.Flux.affine_prediction
#print axioms Erdos657.Velocity.Flux.prediction_recovery
#print axioms Erdos657.Velocity.Flux.proportional_of_predictable
#print axioms Erdos657.Velocity.Flux.separated_predictions
#print axioms Erdos657.Velocity.Flux.planar_of_predictable
#print axioms Erdos657.Velocity.Flux.extend_images
#print axioms Erdos657.Velocity.Flux.lift_image_len
#print axioms Erdos657.Velocity.Flux.project_transfer
#print axioms Erdos657.Velocity.Flux.project_predict
#print axioms Erdos657.Velocity.Flux.value_orbit
#print axioms Erdos657.Velocity.Flux.count_product
#print axioms Erdos657.Velocity.Flux.collisions
#print axioms Erdos657.Velocity.Flux.predictable_of_projections
#print axioms Erdos657.Velocity.Flux.planar_of_projections
#print axioms Erdos657.Velocity.Flux.offset_predict
#print axioms Erdos657.Velocity.Flux.offset_transfer
#print axioms Erdos657.Velocity.Flux.offset_pair
#print axioms Erdos657.Velocity.Flux.sparse_offsets
#print axioms Erdos657.Finite.minimum_from_projections
#print axioms Erdos657.Finite.minimum_from_predictions
