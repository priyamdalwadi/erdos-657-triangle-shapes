import AffineAudit
import GridSeparated
import Lean.Replay
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Unramified.Field

/-!
# Replay the geometric extension over the previous stage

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
    `AdaptiveCosts,
    `AdaptiveRadius,
    `AdaptiveNet,
    `AdaptiveLabels,
    `AdaptivePartition,
    `AdaptiveRepresentative,
    `AdaptiveOptions,
    `AdaptiveLine,
    `AdaptivePatch,
    `AdaptiveOverlap,
    `AdaptiveBucketing,
    `AdaptiveData,
    `GridJoinedEligible,
    `AdaptiveLaw,
    `AdaptiveSigns,
    `AdaptiveShifts,
    `AdaptiveSelect,
    `AdaptiveRestrict,
    `GridJoinedAnchor,
    `GridJoinedMiss,
    `GridJoinedCost,
    `GridJoinedBands,
    `GridJoinedNet,
    `GridJoinedCapture,
    `GridJoinedWidth,
    `AdaptiveGain,
    `AdaptiveMinimal,
    `AdaptiveNormalize,
    `AdaptiveTube,
    `TubeExact,
    `AdaptiveMajority,
    `GridJoinedFamily,
    `GridJoinedDisk,
    `GridJoinedSelect,
    `GridJoinedUniform,
    `BandHeight,
    `BandMark,
    `BandMotion,
    `BandCharge,
    `BandStrip,
    `BandPoint,
    `BandUniform,
    `BandReturn,
    `BandSeparate,
    `BandIncompatible,
    `ZoomRanks,
    `ZoomCover,
    `ZoomStar,
    `ZoomForce,
    `ZoomNet,
    `BandSide,
    `BandExtract,
    `BandOrient,
    `BandExpand,
    `TubeRecenter,
    `BandDiffuse,
    `ZoomDiffuse,
    `ZoomTransfer,
    `ZoomIslands,
    `ZoomPiece,
    `BandConcentration,
    `BandIslands,
    `BandGraph,
    `DriveSupport,
    `DriveStep,
    `DriveBlocks,
    `DriveSparse,
    `DriveRows,
    `DriveBridge,
    `DriveFinish,
    `DriveSample,
    `DriveUniform,
    `DriveMatrix,
    `DriveProbe,
    `DriveSignal,
    `DriveChart,
    `DriveAvoid,
    `DriveStable,
    `DriveNextField,
    `DriveNextProbe,
    `DriveNextAction,
    `DriveNextFinite,
    `DriveNextRecover,
    `DriveNextFrame,
    `DriveNextChart,
    `DriveNextRank,
    `DriveNextCore,
    `DriveNextVelocity,
    `DriveSampled,
    `ZoomTreeRank,
    `ZoomTreeOrder,
    `ZoomTreeSpread,
    `ZoomTreeTail,
    `GeometryJoined,
    `GeometryAudit]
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
  for key in [`Erdos657.Geometry.Bands.diffuse_exclusion,
      `Erdos657.Geometry.Bands.island_concentration,
      `Erdos657.Geometry.Bands.graph_of_islands,
      `Erdos657.Velocity.Flux.velocity_fields,
      `Erdos657.Velocity.Flux.velocity_of_sampled,
      `Erdos657.Finite.trdeg_from_islands,
      `Erdos657.Finite.minimum_from_geometry] do
    if (env.find? key).isNone then throwError "Missing replayed theorem {key}"
  logInfo m!"Kernel replay complete for {names.length} modules."
