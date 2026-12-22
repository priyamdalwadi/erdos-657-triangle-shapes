import SpanJoined
import BoundedField
import Lean.Replay
import Mathlib.Combinatorics.Pigeonhole

/-!
# Replay the entire affine extension over the previous stage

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
    `GridPeak,
    `GridRange,
    `GridExtract,
    `GridRankCapture,
    `GridStretch,
    `GridTube,
    `GridAnchor,
    `IsleShift,
    `IsleAngle,
    `IsleCount,
    `IsleClump,
    `IsleReturn,
    `IsleZoom,
    `IsleProjection,
    `FluxDual,
    `FluxFit,
    `FluxFinish,
    `FluxPeel,
    `FluxDecay,
    `FluxUniform,
    `FluxDrop,
    `FluxLocal,
    `FluxTest,
    `AffineTriple,
    `AffineQuadratic,
    `AffineMetric,
    `AffineBound,
    `AffineChart,
    `AffinePopular,
    `AffineAvoid,
    `AffineDense,
    `AffinePin,
    `AffineJoined,
    `AffineAudit,
    `GridSeparated]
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
  for key in [`Erdos657.Affine.affine_field, `Erdos657.Affine.dense_field,
      `Erdos657.Affine.pin_field, `Erdos657.Finite.minimum_from_pin,
      `Erdos657.Finite.minimum_from_progress, `Erdos657.Geometry.Tube.anchored_regular] do
    if (env.find? key).isNone then throwError "Missing replayed theorem {key}"
  logInfo m!"Kernel replay complete for {names.length} modules."
