import RefinementAudit
import Mathlib.Analysis.Real.Cardinality
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Lean.Replay

/-!
# Replay the partition extension over the previous stage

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
    `GeoTreeAngles,
    `GeoTreeChain,
    `GeoTreeAlternative,
    `GeoTreeDetect,
    `GeoTreeChoice,
    `GeoTreeVisible,
    `IslandForceRankFamily,
    `GeoTreePrune,
    `GeoTreeData,
    `IslandForceRankInterval,
    `IslandForceRankScore,
    `IslandForceRankCharge,
    `IslandForceRank,
    `GeoTreeRank,
    `IslandForceRankLength,
    `GeoTreeDisplay,
    `ShellCenter,
    `ShellHeavy,
    `ShellSatellite,
    `ShellRing,
    `ShellIsolate,
    `ShellGuard,
    `ShellMany,
    `ShellThin,
    `ShellBudget,
    `ShellCover,
    `ShellDisjoint,
    `ShellPartition,
    `VFlowElim,
    `VFlowGeom,
    `VFlowQuartic,
    `VFlowRepeat,
    `VFlowFields,
    `VFlowSolve,
    `VFlowBridge,
    `VFlowCommon,
    `VFlowLimit,
    `VFlowDense,
    `VFlowPivot,
    `VFlowExtend,
    `VFlowOrbit,
    `PartitionJoined,
    `PartitionAudit]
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
  for key in [`Erdos657.Geometry.Shells.separated_disks,
      `Erdos657.Geometry.Shells.isolated_in,
      `Erdos657.Geometry.IslandForce.rank_bound,
      `Erdos657.Geometry.IslandForce.length_family,
      `Erdos657.Geometry.Tree.embedded_depth,
      `Erdos657.Geometry.Tree.projection_choice,
      `Erdos657.Velocity.Flux.orbit_degree,
      `Erdos657.Velocity.Flux.sparse_degrees,
      `Erdos657.Velocity.Flux.planar_of_pivot,
      `Erdos657.Finite.minimum_from_dense_degrees,
      `Erdos657.Finite.minimum_from_one_pivot] do
    if (env.find? key).isNone then throwError "Missing replayed theorem {key}"
  logInfo m!"Kernel replay complete for {names.length} modules."
