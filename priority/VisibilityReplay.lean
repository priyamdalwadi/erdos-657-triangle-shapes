import HierarchyAudit
import Lean.Replay

/-!
# Replay the visibility extension over the previous stage

The target modules are deliberately absent from the imports. Apply
Lean's kernel replay function to their saved declarations in dependency
order, keeping the previously checked environment in memory. No new
declarations are added to the elaborator by the replay.
-/

open Lean Elab Command in
run_cmd do
  let base ← getEnv
  let mut env := base.toKernelEnv
  let names : List Name := [
    `NestedCutsDecay,
    `LayoutRounding,
    `LayoutCountTag,
    `LayoutCombine,
    `LayoutAnchors,
    `LayoutCells,
    `LayoutChooseRadius,
    `LayoutChoose,
    `LayoutCountMass,
    `LayoutCount,
    `LayoutCountRoom,
    `LayoutFromCuts,
    `LayoutLimits,
    `LayoutObstruction,
    `LayoutVisibleCore,
    `LayoutVisible,
    `LayoutView,
    `LayoutCutoff,
    `LayoutExclusion,
    `LayoutTangent,
    `LayoutPersistent,
    `LayoutSparse,
    `LayoutPressure,
    `LayoutRemaining,
    `LayoutGraph,
    `LayoutVisibleSplit,
    `VisibilityJoined,
    `VisibilityAudit]
  for key in [`Nr.Cr.DF.s, `Nr.Cr.ke.x, `check_planar, `Minimum657.erdos_davies_657,
      `Minimum657.Scope.core_via_prior, `Minimum657.Scope.many_via_prior] do
    if base.contains key then throwError "Unexpected prior conclusion {key}"
  for name in names do
    if (base.getModuleIdx? name).isSome then throwError "Already imported {name}"
    let path ← findOLean name
    let mut paths := #[path]
    let server := OLeanLevel.server.adjustFileName path
    if ← server.pathExists then
      paths := paths.push server
      let priv := OLeanLevel.private.adjustFileName path
      if ← priv.pathExists then
        paths := paths.push priv
    let parts ← readModuleDataParts paths
    if h : parts.size = 0 then throwError "No data for {name}" else
      let data := parts[parts.size-1].1
      let mut cs : Std.HashMap Name ConstantInfo := {}
      for n in data.constNames, ci in data.constants do
        if let .axiomInfo _ := ci then throwError "Axiom in target module {name} at {n}"
        cs := cs.insert n ci
      env ← env.replay cs
      logInfo m!"replayed {name} ({cs.size} declarations)"
  for key in [`Erdos657.Geometry.Shells.round_layout,
      `Erdos657.Geometry.Shells.visible_disks,
      `Erdos657.Geometry.Shells.forced_tangent,
      `Erdos657.Geometry.Shells.tangent_pressure,
      `Erdos657.Geometry.Shells.no_graph_without_tangent,
      `Erdos657.Geometry.Shells.no_graph_clear,
      `Erdos657.Geometry.Shells.islands_of_tangent,
      `Erdos657.Finite.minimum_from_tangent_projections,
      `Erdos657.Finite.minimum_from_tangent_predictions] do
    if (env.find? key).isNone then throwError "Missing replayed theorem {key}"
  logInfo m!"Kernel replay complete for {names.length} modules."
