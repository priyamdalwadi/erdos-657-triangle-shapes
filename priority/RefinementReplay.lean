import GeometryAudit
import Lean.Replay

/-!
# Replay the refinement over the previous stage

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
    `GeoTreeCuts,
    `GeoTreeWindow,
    `GeoTreeEstimate,
    `GeoTreeJoined,
    `GeoTreeLag,
    `GeoTreeShadow,
    `GeoTreeTail,
    `GeoTreeComplex,
    `GeoTreeDirections,
    `GeoTreeMotion,
    `IslandForceCore,
    `IslandForceAsym,
    `IslandForceCode,
    `IslandForceFamily,
    `IslandForceProjection,
    `IslandForceTurn,
    `ShellWindow,
    `ShellChunk,
    `ShellJoint,
    `ShellLabels,
    `ShellPins,
    `ShellSlice,
    `ShellPair,
    `VFlowError,
    `VFlowProbe,
    `VFlowSecant,
    `VFlowCell,
    `VFlowCode,
    `VFlowDegree,
    `VFlowRefine,
    `VFlowFrame,
    `VFlowFixed,
    `VFlowFinish,
    `VFlowScalar,
    `VFlowRatio,
    `VFlowPins,
    `RefinementJoined,
    `RefinementAudit]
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
  for key in [`Erdos657.Geometry.Shells.two_shells,
      `Erdos657.Geometry.Shells.joint_chunk,
      `Erdos657.Geometry.Tree.geometric_tail,
      `Erdos657.Geometry.Tree.shadow_tail,
      `Erdos657.Geometry.IslandForce.family_forces,
      `Erdos657.Geometry.IslandForce.visible_forces,
      `Erdos657.Velocity.Flux.length_generation,
      `Erdos657.Velocity.Flux.core_of_ratio,
      `Erdos657.Finite.minimum_from_ratios,
      `Erdos657.Geometry.Tree.complex_tail,
      `Erdos657.Geometry.Tree.exists_projection,
      `Erdos657.Geometry.IslandForce.extract_turns,
      `Erdos657.Finite.minimum_from_two_pins] do
    if (env.find? key).isNone then throwError "Missing replayed theorem {key}"
  logInfo m!"Kernel replay complete for {names.length} modules."
