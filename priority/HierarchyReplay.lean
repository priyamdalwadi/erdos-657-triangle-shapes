import PartitionAudit
import Erdos657.VelocityAffine
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Lean.Replay

/-!
# Replay the hierarchy extension over the previous stage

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
    `GeoTreeWeights,
    `IslandForceBinPath,
    `IslandForceBinOrder,
    `IslandForceBinPredict,
    `IslandForceBinRound,
    `IslandForceBinKeep,
    `IslandForceBinMeasure,
    `IslandForceBinTarget,
    `IslandForceBinPin,
    `GeoTreePin,
    `GuardMergeScale,
    `ShellBoth,
    `ShellLocal,
    `GuardMergeNet,
    `GuardMerge,
    `IslandForceBinCredit,
    `IslandForceBinBill,
    `IslandForceBinSplit,
    `IslandForceBinNode,
    `IslandForceBinRun,
    `IslandForceBinLayer,
    `IslandForceBinQuant,
    `IslandForceBinEnds,
    `IslandForceBinProfit,
    `IslandForceBinAccount,
    `IslandForceBinEntropy,
    `IslandForceBinMask,
    `IslandForceBinSave,
    `IslandForceBinWeighted,
    `IslandForceBinLoss,
    `IslandForceBinDetect,
    `NestedCutsAddress,
    `NestedCutsPrune,
    `NestedCutsMass,
    `NestedCuts,
    `NestedCutsPlan,
    `ShellDiagonal,
    `ShellEnergy,
    `ShellDrop,
    `ShellTypical,
    `ShellAdaptive,
    `ShellConsequence,
    `ShellCoupled,
    `ShellLayers,
    `ShellLayerGap,
    `ShellNested,
    `ShellReduction,
    `VFlowMix,
    `VFlowFlat,
    `VFlowList,
    `VFlowRelative,
    `VFlowDispersed,
    `VFlowProportion,
    `VFlowExactSkew,
    `VFlowExactPlane,
    `VFlowExactPins,
    `VFlowExactPredict,
    `VFlowExactRecover,
    `VFlowExactCriterion,
    `VFlowExactProject,
    `VFlowExactCollide,
    `VFlowExactShadow,
    `VFlowExactOffset,
    `HierarchyJoined,
    `HierarchyAudit]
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
  for key in [`Erdos657.Geometry.Shells.simultaneous_drop,
      `Erdos657.Geometry.Shells.typical_scale,
      `Erdos657.Geometry.Shells.adaptive_pair,
      `Erdos657.Geometry.Shells.layer_selection,
      `Erdos657.Geometry.Shells.islands_of_layers,
      `Erdos657.Geometry.IslandForce.Bin.pin_rank,
      `Erdos657.Geometry.Tree.Transverse.pinned_detect,
      `Erdos657.Geometry.IslandForce.Bin.pinned_entropy,
      `Erdos657.Geometry.IslandForce.Bin.entropy_detect,
      `Erdos657.Velocity.Flux.separated_scales,
      `Erdos657.Velocity.Flux.prediction_recovery,
      `Erdos657.Velocity.Flux.planar_of_projections,
      `Erdos657.Velocity.Flux.sparse_offsets,
      `Erdos657.Finite.minimum_from_projections,
      `Erdos657.Finite.minimum_from_predictions,
      `Erdos657.Geometry.Shells.islands_of_nested,
      `Erdos657.Geometry.Shells.NestedCuts.ties] do
    if (env.find? key).isNone then throwError "Missing replayed theorem {key}"
  logInfo m!"Kernel replay complete for {names.length} modules."
