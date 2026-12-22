# Lean audit of the three hypotheses for Erdős–Davies 657

**The triangle-shape argument has two remaining geometric inputs.** Of the three statements in [Reduction.lean](../formal/Erdos657/Reduction.lean), square uniformity and the lower bound on shapes are now proved without the earlier planar conclusion. The bounded-degree reduction remains open on this route. A separate check proves all three statements by using the earlier planar theorem.

**Persistent cancellation.** [LayoutGraph](../priority/LayoutGraph.lean) proves graph exclusion under a uniform lower bound on the sum projection. [LayoutPressure](../priority/LayoutPressure.lean) forces near cancellation on every large subset of some positive fraction under the graph assumptions. The remaining theorem [VisibilityJoined](../priority/VisibilityJoined.lean) takes `TangentGap` alongside `ProjectionRich` or `PredictablePair`. These inputs are open. See the [details and quantifiers](refined-estimates.md#graph-exclusion-under-a-projection-bound).

**Nested partitions.** [HierarchyJoined](../priority/HierarchyJoined.lean) gives two conditional implications. Each needs the [nested two-disk exclusion](../priority/ShellNested.lean). The second input can be [ProjectionRich](../priority/VFlowExactShadow.lean) or [PredictablePair](../priority/VFlowExactCriterion.lean). All three conditions remain open. The [proof map](refined-estimates.md#nested-partitions-and-projection-tests) describes the new partition and counting estimates.

**One-pivot reduction.** [PartitionJoined](../priority/PartitionJoined.lean) gives two further sufficient conditions alongside `IslandGap`. [DenseDegree](../priority/VFlowDense.lean) asks for bounded individual degrees on many scaled squared distances. [PivotBound](../priority/VFlowPivot.lean) tests frequently repeated distances from one point. The [separated partition](../priority/ShellPartition.lean) controls the number, populations and losses of small disks. The [proof map](refined-estimates.md#partitions-and-individual-degrees) explains why these estimates still leave both inputs open.

**Two-pin reduction.** [RefinementJoined](../priority/RefinementJoined.lean) proves `minimum_from_two_pins` under `IslandGap` and `PinBound`. Both remain open. This route avoids the velocity estimate if the pin condition can be proved. [Joint concentration](../priority/ShellJoint.lean) and [length generation](../priority/VFlowFinish.lean) narrow the two questions. See the [proof map](refined-estimates.md#separated-disks-and-two-pins) and the [check transcript](../priority/refinement-result.txt).

**Geometric reduction.** [GeometryJoined](../priority/GeometryJoined.lean) checks `minimum_from_geometry` under `IslandGap` and `SampledDecay`. [Graph exclusion for diffuse horizontal samples](../priority/BandDiffuse.lean) is proved. A possible obstruction must contain two separated concentrations. The velocity argument handles small distance classes and bounds the transcendence degree of fields on regular rows. It still needs a uniform estimate for the larger classes. The [proof map](refined-estimates.md#the-diffuse-graph-case) explains the quantifiers. The [Lean transcript](../priority/geometry-result.txt) prints both outstanding hypotheses.

**Three extensions.** The [affine theorem](../priority/AffineAvoid.lean) allows arbitrary invertible affine changes to field coordinates. The [pair theorem](../priority/AffineDense.lean) only requires that a fixed positive fraction of all ordered pairs have squared distances in one scaled field. The [single-pin theorem](../priority/AffinePin.lean) obtains such a fraction from one point seeing many frequently repeated labels in that scaled field. All size bounds are uniform for fixed degree and proportion bounds. See the [derivation](refined-estimates.md#from-one-pin-to-a-common-coordinate-field) and the [statements and axiom report](../priority/affine-result.txt).

[AffineJoined](../priority/AffineJoined.lean) gives two conditional routes to the full limit. `minimum_from_pin` needs the existence of a point and label set as in `PinInput`. This is a separate way to approach the bounded-degree reduction. `minimum_from_progress` uses graph exclusion and a uniform estimate on updates of coefficient vectors. Neither route currently proves the unrestricted result.

**The underlying bounded-degree theorem.** For each $b,C$ there is a single size threshold such that every larger proper set $P$ in $K^2$ has more than $C|P|$ distances, for every real subfield $K$ of degree at most $b$. The field can vary with $P$. This includes rational coordinates. [BoundedField](../priority/BoundedField.lean) proves `Erdos657.Finite.bounded_field` by combining the two shape bounds. Its [transcript](../priority/span-result.txt) displays the full statement. The same file proves that retaining any fixed positive fraction in such a field, allowing the fraction to depend on $C$, would suffice for the unrestricted result. This last implication requires a construction of the retained set.

[The span reduction](../priority/SpanJoined.lean), `Erdos657.Finite.minimum_from_restricted`, takes **RestrictedExclusion and SpanRigidity**. The graph test can be restricted to two types of configurations. The velocity test can be restricted to the span of a selected family of bounded size. The [motion and velocity estimates](../priority/motion-result.txt) and the [two reductions](../priority/span-result.txt) have separate transcripts. Both tests still require a proof uniform in the sample size.

[The two-input theorem](../priority/TwoJoined.lean), `Erdos657.Finite.minimum_from_two`, takes **GraphExclusion and StressGap**. It proves `Erdos657.Finite.places : Lower.PlaceInput` and `Erdos657.Finite.many_shapes : Reduction.ManyShapes` with no remaining hypotheses. The proof uses the intermediate results identified below. Of the four later steps, packing and the local construction are proved. See the [marked incidence and pinning transcript](../priority/alpha-result.txt), the [local proof transcript](../priority/atom-result.txt) and the [proof map](refined-estimates.md).

[The lifting theorem](../priority/LiftJoined.lean), `Erdos657.Finite.minimum_from_alphabet`, takes **GraphExclusion, StressGap and AlphabetInput**. [AlphabetInput](../priority/LiftBuild.lean) asks for a uniform bound on the number of joint leading-digit classes on a large subset at a single prime, under the stated spread and nonterminal conditions. [The table construction](../priority/LiftTable.lean) and [normalization](../priority/LiftBuild.lean) give the complex coordinates required by [the packing argument for arrays](../priority/FlexResidual.lean). The [array transcript](../priority/flex-result.txt) and [lifting transcript](../priority/lift-result.txt) cover these 23 modules. This proves the simultaneous part of the local argument conditional on the single-prime estimate.

[An intermediate theorem](../priority/ClassJoined.lean), `Erdos657.Finite.minimum_from_near`, takes **GraphExclusion, StressGap and ApproxClassInput**. The [class condition](../priority/ClassUpgrade.lean) asks for boundedly many leading-digit classes per relevant prime and a bounded list of sets approximating large classes across primes. The [transcript](../priority/class-result.txt) shows the three mathematical arguments explicitly.

[The packing theorem and its application](../priority/ThreeJoined.lean), `Erdos657.Finite.minimum_from_three`, takes **GraphExclusion, StressGap and RegionInput**. [TurnFinish](../priority/TurnFinish.lean) proves `Erdos657.Geometry.packing : Core.Packing` with no hypotheses. The [transcript](../priority/packing-result.txt) collects the proof checks and kernel replays for 44 modules. The [proof map](refined-estimates.md) explains how selecting a more regular sublist avoids assuming a comparison count for every sublist.

[The local reduction](../priority/BranchJoined.lean), `Erdos657.Finite.minimum_from_step`, takes **GraphExclusion, StressGap and StepInput**. [The local construction](../priority/BranchFinish.lean) now includes a uniform depth bound and the assembly of consecutive refinements. The [local transcript](../priority/branch-result.txt) records this check. [The next theorem](../priority/LeadJoined.lean), `Erdos657.Finite.minimum_from_balanced`, further reduces the local input to **BalancedInput**. The two leading scales and control of the combined exceptional set are in [the corresponding transcript](../priority/leading-result.txt). The subsequent steps above reduce the existence of a common refinement to the single-prime estimate.

[The earlier theorem](../priority/RichJoined.lean), `Erdos657.Finite.minimum_from_remaining`, takes **ResidualBound, GraphExclusion, StressGap and RegionInput**. A [five-input version](../priority/Refined.lean) separates out `SmallIncidence`, now proved in [RichIncidence](../priority/RichIncidence.lean) using an additional intermediate rich-motion bound of ThVerg. The [five-input transcript](../priority/refined-result.txt) and [four-input transcript](../priority/rich-result.txt) record the theorem types and kernel replays. These builds check that the earlier planar conclusion and its derived implications are absent.

The original joint [manuscript theorem](../priority/Joined.lean) is `Erdos657.Finite.minimum_from_four`. It gives the limit of the actual minimum over all proper $n$-point sets, conditional on exactly the four inputs below. It imports the arithmetic theorem and the finite estimates in one Lean 4.34.1 environment. A build-time check rejects the presence of the prior solution and its two derived implications. Its [output](../priority/joined-result.txt) records the full types. In particular, the arithmetic result no longer appears as a parameter.

## Which conclusions have been checked?

| Original input | Without the prior planar conclusion | With the full prior solution |
| --- | --- | --- |
| [CoreReduction](../formal/Erdos657/Reduction.lean) | [core_of_three](../priority/FiniteFrontier.lean) now has [packing](../priority/TurnFinish.lean). The charts and velocity inputs reduce to graph exclusion and the stress bound. | [core_via_prior](../priority/PriorConsequences.lean) has no parameters. |
| [SquareUniformity](../formal/Erdos657/Reduction.lean) | [square_uniformity](../arithmetic/SexticApplication.lean) has no parameters. It uses genus-two point counting. | The same arithmetic proof. |
| [ManyShapes](../formal/Erdos657/Reduction.lean) | [many_shapes](../priority/TwoJoined.lean) has no parameters. It applies [many_of_places](../priority/FiniteFrontier.lean) to the proved local construction. | [many_via_prior](../priority/PriorConsequences.lean) has no parameters. |

[Diagnostic.lean](../priority/Diagnostic.lean) proves the conjunction on Lean 4.34.1, using [ThVerg's earlier solution](https://github.com/lefttosolve2/open-math-agents/commit/a54e93325ec039af055f540cb08535eec0e81702) and the [Project 08 point bound](https://math.mit.edu/~drew/alpoge-anon-claude/projects/08-uniform-mordell-count/). The result is useful for checking the exact statements and for distinguishing two proof routes. Credit for the earlier solution belongs to ThVerg.

### Why the distinction matters

For every fixed $C$, the earlier theorem excludes sufficiently large proper sets with $q\le Cn$. Such sets are precisely the input to the core implication. A set over a real subfield also maps injectively to the real plane, preserving properness and the distance count. The same threshold therefore excludes every large input to the shape implication. Lean proves both implications by contradiction. This provides no construction of the retained field and no entropy estimate.

[Scope.lean](../priority/Scope.lean) proves, for any proof of square uniformity, the equivalence

$$
\text{PlanarDivergence}\quad\Longleftrightarrow\quad
\text{CoreReduction}\ \wedge\ \text{ManyShapes}.
$$

The prior planar conclusion is kept out of the manuscript proof. It would be circular to invoke the implications derived from the earlier conclusion as evidence for a new argument establishing that conclusion.

## What the manuscript route proves

1. **Arithmetic.** [AuditArithmetic.lean](../arithmetic/AuditArithmetic.lean) checks the full sextic statement with explicit square witnesses, including zero. The bound is a maximum over all permitted degrees. The use of the Project 08 affine theorem and the replay procedure are [documented separately](../arithmetic/README.md).
2. **Geometry.** Selection gives a large configuration with rich equal-length rows. The line obstruction is handled using progression-free difference sets and triangle removal. The field construction, reconstruction from anchors, control of the normalized secant, subtraction of its diagonal component and the transfer to the retained real field have Lean proofs. The resulting field degree is at most twice the product of the chart count and the packing bound.
3. **Shape entropy.** [Progression.lean](../priority/Progression.lean) proves $2^r|U|^4\le11|U-U|^4$ for a progression-free set in a rational vector space when $r\ge500$ and $2^{r^{100}}\le|U|$. [Bsg.lean](../formal/Erdos657/Bsg.lean) proves a polynomial Balog–Szemerédi–Gowers estimate. Together these supply [the energy estimate](../priority/EnergyBridge.lean). We use the smaller gain $cN^{1/200}/\log N$ for $N=\log n$ in the Lean argument. This suffices for the required exponent $27/10$. The formalization makes no claim to have verified the stronger quantitative gain from the draft.
4. **Incidences.** [MixedPrior.lean](../priority/MixedPrior.lean) and [Mixed.lean](../formal/Erdos657/Mixed.lean) give the mixed-distance bound. The [binning calculation](../formal/Erdos657/Bins.lean), [posterior pair estimate](../formal/Erdos657/Pair.lean), [subadditivity](../formal/Erdos657/Subadditivity.lean) and [repetition correction](../formal/Erdos657/Repetitions.lean) connect the two energy bounds to the lower entropy estimate.
5. **Direction recovery.** The field $K(i)$ has degree at most $2b$. Equal finite valuations force integral ratios. Equal integer logarithmic bins at all embeddings then give a uniform finite list of ratios. [Index.lean](../formal/Erdos657/Index.lean) pays for the remaining index. [Sites.lean](../formal/Erdos657/Sites.lean) transfers successful tests from one gap to the other using the oriented shape. [Tests.lean](../formal/Erdos657/Tests.lean) bounds the total cost for any ordered list of tests. [Recovery.lean](../formal/Erdos657/Recovery.lean) and [Decoder.lean](../formal/Erdos657/Decoder.lean) average over actual triples and pay for the site labels.

The original progression and mixed-distance estimates reuse only a restricted prefix of the earlier source. [prepare_finite.py](../priority/prepare_finite.py) cuts the prepared file at line 2349, long before the finite-scale contradiction and final theorem. Six intermediate results are used directly. They are `Nr.Cr.Vn.iU`, `Nr.Cr.HK.pR`, `Nr.Cr.HK.sR`, `Nr.Sw.Circle.tP`, `Nr.Cr.Cs.Rt` and `Nr.Cr.Cs.na`.

## Original four steps and their refinements

| Lean predicate | Required argument |
| --- | --- |
| [Core.Packing](../formal/Erdos657/Core.lean) | **Proved.** Cover normalized arrays from field embeddings by boundedly many cells at every fixed resolution, uniformly in the number of sites. |
| [Derivative.RegularCharts](../formal/Erdos657/Derivative.lean) | Find one bounded family of large subsets supporting normalized charts for all embeddings with uniform diameter, row richness and covariance estimates. |
| [Perturb.VelocityRigidity](../formal/Erdos657/Perturb.lean) | Obtain a positive lower bound for comparison defects of centered unit velocities orthogonal to the diagonal motions on a regular chart. |
| [Lower.PlaceInput](../formal/Erdos657/Places.lean) | **Proved.** Construct common bounded site labels, a small exceptional set and inexpensive auxiliary records. The combined data and tested coordinates must identify all finite valuations and archimedean logarithmic bins. |

The last condition includes quantitative requirements. For large $n$ there may be at most $n/10000$ exceptional first sites. For each other first site and each test, at most $n/4000$ second sites can cause a detected failure. The auxiliary symbols must have a probability budget at most one and average negative log cost at most $\log(n)/2000$. The new [local construction](../priority/AtomFinish.lean) supplies this data through [the existing reduction](../priority/TwoJoined.lean).

## Evidence and reproduction

[Set up the workspace](../LEAN.md#rebuild-from-the-archive-or-a-clone) before running the commands below. The workspace root is the parent of the `erdos657` directory.

The portable [Lean 4.33.1 project](../formal/README.md) contains 84 modules. [Audit.lean](../formal/Audit.lean) prints dependencies for 499 public lemmas and theorems. The only axioms appearing in that output were `propext`, `Classical.choice` and `Quot.sound`. A clean axiom list is compatible with a theorem taking explicit hypotheses. Read the theorem types alongside the lists. LeanChecker replays declarations using Lean's own kernel relative to the imports. The result is a machine check. Human peer review remains separate.

The [arithmetic transcript](../arithmetic/result.txt) records the declaration count, explicit target, axioms and both kernel replays. The [finite proof transcript](../priority/finite-result.txt) and [separate logical audit](../priority/diagnostic-result.txt) show the dependency distinction. Neither the massive external proof export nor the prior submission's source is redistributed with these files.

### Required inputs

* Save the [pinned 522,091-byte Lean submission](https://raw.githubusercontent.com/lefttosolve2/open-math-agents/a54e93325ec039af055f540cb08535eec0e81702/proofs/Erdos657.erdos_657.lean) as `tmp/lean657/ThVerg-review.txt` relative to the workspace root. Its SHA-256 must be `2ce8c098a9e4cb717e892c69e7edc7bc8e9d3cc0c18e66575ea18c48af840d99`. Use the original UTF-8 bytes. The [preparation script](../priority/prepare_check.py) verifies that hash and replaces the challenge import and final type lookup. The finite check then truncates the body.
* Follow the [arithmetic instructions](../arithmetic/README.md) for the Project 08 export and Lean 4.34.1 installation. Keep the two toolchains separate. The joined check copies Lean source files and rebuilds them.
* In the Lean 4.33.1 project run the commands in [its README](../formal/README.md). From that same directory run `lake env python ../priority/verify_finite.py`. This leaves the complete prior result out of the imported modules. It builds the finite prefix and replays the four files using its results.
### Joined check on Lean 4.34.1

After the prerequisites above, run this once from the workspace root.

```sh
python erdos657/priority/verify_joined.py visibility
```

This runs the entire chain through `GeometryAudit`, including the special cases and the conditional limits. Earlier stopping points are optional. Each row includes the previous rows.

| Mode | Last check added |
| --- | --- |
| `independent` | Five-input theorem |
| `rich` | Additional intermediate motion estimate and shared incidence bound |
| `packing` | Uniform packing |
| `branches` | Uniform depth and assembly of refinements |
| `leading` | Simultaneous leading scales and exceptional sets |
| `classes` | Recovery of exact classes from approximate sets |
| `flex` | Packing for finite arrays |
| `lift` | Complex realization of bounded residue tables |
| `alpha` | Marked incidence, hyperbola and pinning arguments |
| `atom` | Local construction, shape lower bound and `minimum_from_two` |
| `motion` | Grid energy, approximate shifts and orthogonal velocity bounds |
| `span` | Restricted graph test, velocity spans, joined theorem and bounded-degree result |
| `affine` | Graph and velocity estimates, affine coordinates, dense pairs, a single pin and the affine audit |
| `geometry` | Diffuse exclusion, the two-disk reduction, small-class decay, field constraints and the combined geometric audit |
| `refinement` | Joint concentration, matching bounds, length generation and the conditional two-pin theorem |
| `partition` | Separated disks, direct matching ranks, projections and conditional individual degree bounds |
| `hierarchy` | Adaptive resolutions, nested partitions, weighted tests and conditional projection bounds |
| `visibility` | Visible projections, persistent tangency and the combined four-stage replay |

### Checking the geometric extension

[VisibilityAudit.lean](../priority/VisibilityAudit.lean) prints the three open conditions, nine theorem types and 76 axiom reports. [VisibilityReplay.lean](../priority/VisibilityReplay.lean) checks 186 declarations in 28 modules over the hierarchy stage.

[MilestonesReplay.lean](../priority/MilestonesReplay.lean) starts again at the earlier geometric baseline with the required affine velocity and mathlib imports. It replays the 174 modules from the four latest stages together, for a total of 1,423 declarations. It checks for 50 selected theorem names afterward. [The transcript](../priority/visibility-result.txt) records both replays. This was a kernel replay over the existing compiled baseline. The reproduction command builds each stage before running its replay.

[HierarchyAudit.lean](../priority/HierarchyAudit.lean) prints three conditions, 17 theorem types and 200 axiom reports. [HierarchyReplay.lean](../priority/HierarchyReplay.lean) replays 575 declarations in 65 modules, starting from the partition stage with the project's affine velocity module and the mathlib logarithm import. The [transcript](../priority/hierarchy-result.txt) records the checks.

[PartitionAudit.lean](../priority/PartitionAudit.lean) prints three conditions, 11 theorem types and 106 axiom reports. [PartitionReplay.lean](../priority/PartitionReplay.lean) replays 300 declarations in 43 modules, adding two mathlib imports to the checked refinement baseline. The [transcript](../priority/partition-result.txt) records the checks.

[RefinementAudit.lean](../priority/RefinementAudit.lean) prints both open hypotheses for the two-pin route, 13 theorem types and 121 axiom reports. [RefinementReplay.lean](../priority/RefinementReplay.lean) checks 362 declarations in 38 modules over the previous geometry stage. The [log](../priority/refinement-result.txt) records both checks. This extension was compiled and replayed over the existing baseline.

[GeometryAudit.lean](../priority/GeometryAudit.lean) prints the two open conditions, seven theorem types and 237 axiom reports. Each report uses a subset of `propext`, `Classical.choice` and `Quot.sound`. The two open conditions are parameters of the final implication. They appear in its type even though they are absent from the axiom list.

[GeometryReplay.lean](../priority/GeometryReplay.lean) starts from the affine stage, the separated-edge estimate and the required mathlib imports. It checks that none of the 95 new target modules has been imported. It rejects axiom declarations and replays 632 saved declarations using the Lean kernel. The [transcript](../priority/geometry-result.txt) records the audit and the full module order. To repeat just the replay after building the geometry stage, run `lake env lean -j2 -s65536 GeometryReplay.lean` from `tmp/m08`. The local check compiled the extension over the existing baseline.

### Checking the affine extension

[AffineAudit.lean](../priority/AffineAudit.lean) prints the three special cases, two conditional implications, the definition of the pin condition and 93 theorem axiom reports. [GridSeparated.lean](../priority/GridSeparated.lean) adds four reports. All 97 use only standard Lean axioms. The [transcript](../priority/affine-result.txt) also records a kernel replay of the 35 modules in this stage.

The original attempt to replay 31 modules in parallel exhausted available memory and was stopped. The driver now groups the earlier extension targets in batches of up to three. For the affine stage it runs [AffineReplay.lean](../priority/AffineReplay.lean) over the earlier stage and mathlib imports. The verifier checks that no target module was imported, reads the compiled declarations, rejects axiom declarations and calls Lean's own `Kernel.Environment.replay` in dependency order. It checks for six expected theorem names after replay. The driver checks the reported order against the entire target list. The 35 modules contain 278 saved declarations. The audit file itself has zero declarations because it only prints and checks.

This replay shares the environment across modules. It checks the declarations relative to the union of the baseline imports and earlier replayed declarations. Each module was also compiled with its own declared imports. Both checks use the same Lean kernel. To repeat just the replay after compiling the affine stage, run `lake env lean -j2 -s65536 AffineReplay.lean` from `tmp/m08`.

The driver generates `RichTools.lean` from the same pinned source. Existing files with conflicting contents are preserved and cause the driver to stop. Use a fresh staging directory if updating an older check.

Use `python erdos657/priority/verify_joined.py diagnostic` only for the separate check with the full prior theorem. The Python driver adapts the two coefficient lookups in the earlier source to mathlib's new argument order. The edited lines are 1041 and 1073 in the prepared file. No theorem statements change.

The earlier source emits some tactic diagnostics and large-exponent warnings. The newer mathlib also issues deprecation warnings. The evidence comes from successful exits, inspection of the theorem types, axiom audits and the subsequent replays.
