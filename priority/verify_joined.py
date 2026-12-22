"""Optional joined check on the arithmetic project's 4.34.1 toolchain.

Run from the workspace after the arithmetic and finite checks. The diagnostic
mode intentionally uses ThVerg's result. No independent module imports it.
"""
import argparse
from hashlib import sha256
from pathlib import Path
import subprocess

from prepare_finite import WORK, stage

SRC = Path(__file__).resolve().parent
ROOT = SRC.parents[1]
TARGET = ROOT / "tmp" / "m08"
LIB = Path(".lake/build/lib/lean")


def port(text):
    """MvPolynomial.coeff changed argument order. Change exactly two lines."""
    result = text.replace("(coeff<|exponent a)", "(fun p : oy => p.coeff (exponent a))")
    result = result.replace("(coeff<|g i)", "(fun p : oy => p.coeff (g i))")
    result = result.replace(",coeff_zero]at e", "]at e").replace(",coeff_zero]at H", "]at H")
    changes = [i for i,(a,b) in enumerate(zip(text.splitlines(), result.splitlines()),1) if a != b]
    if changes != [1041,1073]:
        raise ValueError(f"Unexpected changes {changes}")
    return result


def write(path, content):
    out = TARGET / path
    if out.exists() and out.read_text(encoding="utf8").strip() != content.strip():
        raise ValueError(f"Preserve existing files in {out} before regenerating")
    out.parent.mkdir(exist_ok=True, parents=True)
    out.write_bytes(content.encode("utf8"))


def run(log, args):
    trace = TARGET / log
    print("+", *args, flush=True)
    with trace.open("wb") as stream:
        rc = subprocess.run(["lake", "env", *args], cwd=TARGET, stdout=stream, stderr=subprocess.STDOUT)
    output = trace.read_text(encoding="utf-8", errors="replace")
    print(output[-1000:], flush=True)
    rc.check_returncode()
    if "sorryAx" in output or "PANIC" in output:
        raise ValueError(f"Rejected output in {trace}")


def check(name):
    run(name.replace("/", "-") + ".log", ["lean", "-j3", "-s65536", "-o",
        str(LIB / (name + ".olean")), name + ".lean"])


def replay(label, names):
    """Bound concurrent imports of the large arithmetic environment."""
    traces = []
    for start in range(0, len(names), 3):
        group = names[start:start + 3]
        log = f"{label}-checker-{start // 3}.log"
        run(log, ["leanchecker", "-v", *group])
        output = (TARGET / log).read_text(encoding="utf-8")
        seen = set(output.splitlines())
        for module in group:
            if f"replaying {module}" not in seen:
                raise ValueError(f"Missing replay for {module} in {log}")
        traces.append(output)
    (TARGET / f"{label}-checker.log").write_bytes("".join(traces).encode("utf-8"))


def diagnostic():
    body = port((WORK / "CheckPrior.lean").read_text(encoding="utf-8"))
    assert sha256(body.encode("utf8")).hexdigest() == "24a41c9d9aba7e6c45300006af9255ed5fda10abd50ae0d66cd6c15c8bdfe064"
    write("Compatible.lean", body)
    write("Erdos657/Euclidean.lean", (SRC.parent/"formal/Erdos657/Euclidean.lean").read_text(encoding="utf-8"))
    names = ["Minimum", "Scope", "Bridge", "PriorConsequences", "Diagnostic"]
    for name in names:
        text = (SRC / (name + ".lean")).read_text(encoding="utf8")
        write(name + ".lean", text.replace("import CheckPrior", "import Compatible"))
    for name in ["Compatible","Erdos657/Euclidean",*names]:
        check(name)
    replay("diagnostic", ["Compatible", *names])


def independent():
    write("FiniteTools.lean", port((WORK / "FiniteTools.lean").read_text(encoding="utf-8")))
    for src in (SRC.parent / "formal" / "Erdos657").glob("*.lean"):
        write("Erdos657/" + src.name, src.read_text(encoding="utf-8"))
    write("Erdos657.lean", (SRC.parent / "formal/Erdos657.lean").read_text(encoding="utf-8"))
    write("Minimum.lean", (SRC / "Minimum.lean").read_text(encoding="utf-8"))
    names = ["Progression", "MixedPrior", "EnergyBridge", "FiniteFrontier", "Joined", "Refined"]
    for name in names:
        data = (SRC / (name + ".lean")).read_text(encoding="utf-8")
        assert "import CheckPrior" not in data and "import Compatible" not in data
        write(name + ".lean", data)
    subprocess.run(["lake", "build", "Erdos657"], cwd=TARGET, check=True)
    write("Audit.lean", (SRC.parent / "formal/Audit.lean").read_text(encoding="utf-8"))
    run("port-audit.log", ["lean", "-j2", "-DwarningAsError=true", "Audit.lean"])
    for name in ["FiniteTools", "Minimum", *names]:
        check(name)
    replay("joined", ["Erdos657", "FiniteTools", "Minimum", *names])


def rich_source():
    """Extract the rich-motion estimate and its scope from the pinned submission."""
    lines = (WORK / "CheckPrior.lean").read_text(encoding="utf8").splitlines()
    if lines[2349] != "open Cr.PR Cr.Hr" or lines[2387] != "end Aq":
        raise ValueError("Unexpected rich-motion section")
    scope = [*range(74, 112), *range(114, 131), 372, 504, 516, 1166, 1201, 1212,
             1429, 1527, 2235]
    parts = ["import FiniteTools", *lines[1:4], "noncomputable section",
             *(lines[i - 1] for i in scope), *lines[2349:2388], "end Cr", "end Nr",
             "end", "#check Nr.Cr.Aq.rH", "#print axioms Nr.Cr.Aq.rH"]
    result = "\n".join(parts) + "\n"
    if sha256(result.encode("utf8")).hexdigest() != "d0f807ae483e926f4797f0af81fb3dcf0dcf94027b040394c911004be7e84cab":
        raise ValueError("Unexpected rich-motion source hash")
    return result


def rich():
    """Run after independent(). Keep the additional dependency explicit."""
    write("RichTools.lean", rich_source())
    names = ["RichBudget", "RichClean", "RichTwo", "RichPlane", "RichIncidence", "RichJoined"]
    for name in names:
        source = (SRC / (name + ".lean")).read_text(encoding="utf8")
        if "import CheckPrior" in source or "import Compatible" in source:
            raise ValueError(f"Unexpected dependency in {name}")
        write(name + ".lean", source)
    for name in ["RichTools", *names]:
        check(name)
    replay("rich", ["RichTools", *names])


def replay_extension(label, names):
    """Replay saved declarations in order, sharing the checked baseline."""
    script = label.capitalize() + "Replay.lean"
    log = label + "-checker.log"
    write(script, (SRC / script).read_text(encoding="utf-8"))
    run(log, ["lean", "-j2", "-s65536", script])
    lines = (TARGET / log).read_text(encoding="utf-8").splitlines()
    seen = [line.split()[1] for line in lines if line.startswith("replayed ")]
    if seen != names or f"Kernel replay complete for {len(names)} modules." not in lines:
        raise ValueError("Incomplete or out-of-order kernel replay")


def extension(label, names):
    """Compile a topologically ordered extension of the restricted finite estimates."""
    for name in names:
        source = (SRC / (name + ".lean")).read_text(encoding="utf8")
        if "import CheckPrior" in source or "import Compatible" in source or "import Diagnostic" in source:
            raise ValueError(f"Unexpected dependency in {name}")
        write(name + ".lean", source)
        check(name)
    if label in {"affine", "geometry", "refinement", "partition", "hierarchy", "visibility"}:
        replay_extension(label, names)
    else:
        replay(label, names)


EXTENSIONS = {
    "packing": [
        "RichLocal", "RichSample", "TestScale", "FiniteTilt", "RichFeatures",
        "RichComplex", "TensorScale", "TensorMass", "RichTensor", "RichMatches",
        "RichAgreement", "TensorBalance", "TensorDense", "TensorRatio", "TensorPairs",
        "RichScale", "RichFailure", "RichDense", "RichPacking", "PackingJoined",
        "TensorSelect", "TensorRegular", "TensorFluct", "SelectedPacking", "SelectedFailures",
        "PairReject", "SelectedReject", "TensorError", "TensorBilinear", "TensorDiscard",
        "TensorShift", "TensorApprox", "TensorTransfer", "TensorTail", "TailJoined",
        "RichDomains", "TurnAffine", "TurnCenter", "TurnCross", "TurnSums",
        "TurnSigned", "TurnEstimate", "TurnFinish", "ThreeJoined",
    ],
    "branches": [
        "BranchStep", "BranchLabels", "BranchColors", "BranchSeparation", "BranchRepeat",
        "BranchPath", "BranchAnchor", "BranchLimit", "BranchBudget", "BranchTree",
        "BranchFinish", "BranchJoined",
    ],
    "leading": [
        "LeadRising", "LeadDepth", "LeadBall", "LeadClump", "LeadShell",
        "LeadStable", "LeadWindows", "LeadPool", "LeadAssembly", "LeadFit",
        "LeadOutside", "LeadUnion", "LeadBalance", "LeadFinish", "LeadJoined",
    ],
    "classes": [
        "DigitStep", "DigitInterval", "DigitDiscard", "DigitChild", "DigitDraw",
        "DigitFinish", "DigitJoined",
        "ClassTests", "ClassPacking", "ClassSeparate", "ClassPartners",
        "ClassGroup", "ClassUpgrade", "ClassJoined",
    ],
    "flex": [
        "FlexData", "FlexTransfer", "FlexNet", "FlexEnergy", "FlexTails",
        "FlexErrors", "FlexResidual", "FlexNear", "FlexLift", "FlexJoined",
    ],
    "lift": [
        "LiftNormalize", "LiftScale", "LiftResidue", "LiftRatio", "LiftAction",
        "LiftCode", "LiftBuild", "LiftTableField", "LiftTableSeq", "LiftTableUniform",
        "LiftTable", "LiftFinish", "LiftJoined",
    ],
    "alpha": [
        "RevSpin", "RevTwo", "RevDelete", "RevBound", "RevMarked",
        "AlphaData", "AlphaTypes", "AlphaTwin", "AlphaSum", "AlphaDomain",
        "AlphaCompare", "AlphaFew", "PinRules", "PinPair", "PinCount",
        "PinAxis", "Pinning", "HyperRatio", "HyperPairs", "HyperCount",
    ],
    "atom": [
        "AxisMark", "AxisMotion", "AxisCount", "FirstPin", "TwinPairs",
        "Twin", "CodeCross", "CodeRules", "AtomScale", "AtomMarginal",
        "AtomBound", "AtomFinish", "TwoJoined",
    ],
    "motion": [
        "GridEnergy", "GridBudget", "GridMotion", "GridSupport", "TubeCells",
        "TubeMark", "TubePairs", "TubeCount", "TubeLine", "SpecFrame",
        "SpecClass", "SpecMoment", "SpecTrace", "SpecBound", "SpecChart",
    ],
    "span": [
        "SpecProject", "SpecChoice", "SpecGreedy", "SpecGap", "SpecFinish",
        "TubeWidth", "Islands", "TubeChart", "TubeCase", "TubeSupport",
        "TubeReduce", "SpanJoined", "BoundedField",
    ],
    "affine": [
        "GridPeak", "GridRange", "GridExtract", "GridRankCapture", "GridStretch",
        "GridTube", "GridAnchor",
        "IsleShift", "IsleAngle", "IsleCount", "IsleClump", "IsleReturn",
        "IsleZoom", "IsleProjection",
        "FluxDual", "FluxFit", "FluxFinish", "FluxPeel", "FluxDecay",
        "FluxUniform", "FluxDrop", "FluxLocal", "FluxTest",
        "AffineTriple", "AffineQuadratic", "AffineMetric", "AffineBound", "AffineChart",
        "AffinePopular", "AffineAvoid", "AffineDense", "AffinePin", "AffineJoined", "AffineAudit",
        "GridSeparated",
    ],
    "geometry": [
        "AdaptiveCosts", "AdaptiveRadius", "AdaptiveNet", "AdaptiveLabels",
        "AdaptivePartition", "AdaptiveRepresentative", "AdaptiveOptions", "AdaptiveLine",
        "AdaptivePatch", "AdaptiveOverlap", "AdaptiveBucketing", "AdaptiveData",
        "GridJoinedEligible", "AdaptiveLaw", "AdaptiveSigns", "AdaptiveShifts",
        "AdaptiveSelect", "AdaptiveRestrict", "GridJoinedAnchor", "GridJoinedMiss",
        "GridJoinedCost", "GridJoinedBands", "GridJoinedNet", "GridJoinedCapture",
        "GridJoinedWidth", "AdaptiveGain", "AdaptiveMinimal", "AdaptiveNormalize",
        "AdaptiveTube", "TubeExact", "AdaptiveMajority", "GridJoinedFamily",
        "GridJoinedDisk", "GridJoinedSelect", "GridJoinedUniform", "BandHeight",
        "BandMark", "BandMotion", "BandCharge", "BandStrip",
        "BandPoint", "BandUniform", "BandReturn", "BandSeparate",
        "BandIncompatible", "ZoomRanks", "ZoomCover", "ZoomStar",
        "ZoomForce", "ZoomNet", "BandSide", "BandExtract",
        "BandOrient", "BandExpand", "TubeRecenter", "BandDiffuse",
        "ZoomDiffuse", "ZoomTransfer", "ZoomIslands", "ZoomPiece",
        "BandConcentration", "BandIslands", "BandGraph", "DriveSupport",
        "DriveStep", "DriveBlocks", "DriveSparse", "DriveRows",
        "DriveBridge", "DriveFinish", "DriveSample", "DriveUniform",
        "DriveMatrix", "DriveProbe", "DriveSignal", "DriveChart",
        "DriveAvoid", "DriveStable", "DriveNextField", "DriveNextProbe",
        "DriveNextAction", "DriveNextFinite", "DriveNextRecover", "DriveNextFrame",
        "DriveNextChart", "DriveNextRank", "DriveNextCore", "DriveNextVelocity",
        "DriveSampled", "ZoomTreeRank", "ZoomTreeOrder", "ZoomTreeSpread",
        "ZoomTreeTail", "GeometryJoined", "GeometryAudit",
    ],
    "refinement": [
        "GeoTreeCuts", "GeoTreeWindow", "GeoTreeEstimate", "GeoTreeJoined",
        "GeoTreeLag", "GeoTreeShadow", "GeoTreeTail", "GeoTreeComplex",
        "GeoTreeDirections", "GeoTreeMotion", "IslandForceCore", "IslandForceAsym",
        "IslandForceCode", "IslandForceFamily", "IslandForceProjection", "IslandForceTurn",
        "ShellWindow", "ShellChunk", "ShellJoint", "ShellLabels",
        "ShellPins", "ShellSlice", "ShellPair", "VFlowError",
        "VFlowProbe", "VFlowSecant", "VFlowCell", "VFlowCode",
        "VFlowDegree", "VFlowRefine", "VFlowFrame", "VFlowFixed",
        "VFlowFinish", "VFlowScalar", "VFlowRatio", "VFlowPins",
        "RefinementJoined", "RefinementAudit",
    ],
    "partition": [
        "GeoTreeAngles", "GeoTreeChain", "GeoTreeAlternative", "GeoTreeDetect",
        "GeoTreeChoice", "GeoTreeVisible", "IslandForceRankFamily", "GeoTreePrune",
        "GeoTreeData", "IslandForceRankInterval", "IslandForceRankScore", "IslandForceRankCharge",
        "IslandForceRank", "GeoTreeRank", "IslandForceRankLength", "GeoTreeDisplay",
        "ShellCenter", "ShellHeavy", "ShellSatellite", "ShellRing",
        "ShellIsolate", "ShellGuard", "ShellMany", "ShellThin",
        "ShellBudget", "ShellCover", "ShellDisjoint", "ShellPartition",
        "VFlowElim", "VFlowGeom", "VFlowQuartic", "VFlowRepeat",
        "VFlowFields", "VFlowSolve", "VFlowBridge", "VFlowCommon",
        "VFlowLimit", "VFlowDense", "VFlowPivot", "VFlowExtend",
        "VFlowOrbit", "PartitionJoined", "PartitionAudit",
    ],
    "hierarchy": [
        "GeoTreeWeights", "IslandForceBinPath", "IslandForceBinOrder", "IslandForceBinPredict",
        "IslandForceBinRound", "IslandForceBinKeep", "IslandForceBinMeasure", "IslandForceBinTarget",
        "IslandForceBinPin", "GeoTreePin", "GuardMergeScale", "ShellBoth",
        "ShellLocal", "GuardMergeNet", "GuardMerge", "IslandForceBinCredit",
        "IslandForceBinBill", "IslandForceBinSplit", "IslandForceBinNode", "IslandForceBinRun",
        "IslandForceBinLayer", "IslandForceBinQuant", "IslandForceBinEnds", "IslandForceBinProfit",
        "IslandForceBinAccount", "IslandForceBinEntropy", "IslandForceBinMask", "IslandForceBinSave",
        "IslandForceBinWeighted", "IslandForceBinLoss", "IslandForceBinDetect", "NestedCutsAddress",
        "NestedCutsPrune", "NestedCutsMass", "NestedCuts", "NestedCutsPlan",
        "ShellDiagonal", "ShellEnergy", "ShellDrop", "ShellTypical",
        "ShellAdaptive", "ShellConsequence", "ShellCoupled", "ShellLayers",
        "ShellLayerGap", "ShellNested", "ShellReduction", "VFlowMix",
        "VFlowFlat", "VFlowList", "VFlowRelative", "VFlowDispersed",
        "VFlowProportion", "VFlowExactSkew", "VFlowExactPlane", "VFlowExactPins",
        "VFlowExactPredict", "VFlowExactRecover", "VFlowExactCriterion", "VFlowExactProject",
        "VFlowExactCollide", "VFlowExactShadow", "VFlowExactOffset", "HierarchyJoined",
        "HierarchyAudit",
    ],
    "visibility": [
        "NestedCutsDecay", "LayoutRounding", "LayoutCountTag", "LayoutCombine",
        "LayoutAnchors", "LayoutCells", "LayoutChooseRadius", "LayoutChoose",
        "LayoutCountMass", "LayoutCount", "LayoutCountRoom", "LayoutFromCuts",
        "LayoutLimits", "LayoutObstruction", "LayoutVisibleCore", "LayoutVisible",
        "LayoutView", "LayoutCutoff", "LayoutExclusion", "LayoutTangent",
        "LayoutPersistent", "LayoutSparse", "LayoutPressure", "LayoutRemaining",
        "LayoutGraph", "LayoutVisibleSplit", "VisibilityJoined", "VisibilityAudit",
    ],
}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("independent", "rich", *EXTENSIONS, "diagnostic"))
    args = parser.parse_args()
    stage()
    if args.mode == "diagnostic":
        diagnostic()
    else:
        independent()
        if args.mode != "independent":
            rich()
        if args.mode in EXTENSIONS:
            for name, modules in EXTENSIONS.items():
                extension(name, modules)
                if name == args.mode:
                    break
        if args.mode == "visibility":
            stages = ("refinement", "partition", "hierarchy", "visibility")
            replay_extension("milestones", [m for k in stages for m in EXTENSIONS[k]])
