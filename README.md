# Counting triangle shapes in isosceles-free planar sets

**A proposed alternative proof of the planar Erdős–Davies conjecture**

Priyamdalwadi · 21 December 2026 · Research draft for public review

**Research assistance from OpenAI Codex.** Priyamdalwadi selected the problem and directed the project. Codex searched the literature, developed the proposed arguments, drafted the manuscript and ran the internal checks.

[Read the paper (PDF)](main.pdf) · [LaTeX source](main.tex) · [Lean proof index](LEAN.md) · [Verification archive](review/erdos657-lean-expanded.zip) · [Corrections](CORRECTIONS.md) · [Report an issue](https://github.com/priyamdalwadi/erdos-657-triangle-shapes/issues)

This draft addresses [Erdős Problem 657](https://www.erdosproblems.com/657). If every triple among $n$ points in the plane has three different distances, must the number of distinct positive distances divided by $n$ tend to infinity? Collinear triples are included.

## What Lean verifies

**The triangle-shape proof is complete for coordinates in real number fields of bounded degree.** For each degree bound $b$ and natural number $C$, [`bounded_field`](priority/BoundedField.lean) gives a single threshold above which every such isosceles-free set of $n$ points determines more than $Cn$ distances. The field may vary with the configuration. This includes all sets with rational coordinates.

**The special case extends beyond field-valued coordinates.** The same conclusion holds if an invertible affine map sends the points into $K^2$. It also holds if one common nonzero scale sends the squared distances of at least $n^2/M$ ordered pairs into $K$, for fixed $M>0$. The [proof map](review/refined-estimates.md#from-one-pin-to-a-common-coordinate-field) explains how three equal-length displacements recover the Euclidean metric and how three noncollinear points give the affine coordinates.

The [single-point result](priority/AffinePin.lean) requires just one point with at least $n/A$ such neighbors, provided each of their distances occurs on at least $n/B$ ordered pairs for fixed $A,B>0$. Whether such a point must exist in a hypothetical counterexample is open. [The Lean audit](priority/affine-result.txt) shows the three special cases and the conditional implications for the unrestricted limit.

**Two inputs are still missing for arbitrary real coordinates.** The [nested partition theorem](priority/HierarchyJoined.lean) needs a contradiction for two separated clusters and an arithmetic condition on projections. It also gives a version using exact affine predictions between embeddings. The [proof map](review/refined-estimates.md#nested-partitions-and-projection-tests) and [65-module audit](priority/hierarchy-result.txt) give the hypotheses and the checks.

The earlier [geometric route](priority/GeometryJoined.lean) takes `IslandGap` and `SampledDecay`. Its [transcript](priority/geometry-result.txt) prints both hypotheses, the resulting conditional theorem and 237 axiom reports.

| Step | Status and proof |
| --- | --- |
| Uniform packing | [Proved](priority/TurnFinish.lean) |
| Local arithmetic construction | [Proved, including the lower bound on triangle shapes](priority/TwoJoined.lean) |
| Graph exclusion | [Proved for diffuse horizontal samples](priority/BandDiffuse.lean). [Two separated concentrations](priority/BandIslands.lean) remain to be excluded. [Nested partitions](priority/ShellNested.lean) on both sides are proved. |
| Velocity rigidity | [Small distance classes](priority/DriveSparse.lean) are handled. The [uniform estimate for larger classes](priority/DriveSampled.lean) remains open. |

**Other sufficient conditions.** The [one-pivot theorem](priority/PartitionJoined.lean) asks for a point with many frequently repeated distances whose squares have individually bounded algebraic degrees after one common scaling. The distances may belong to different number fields. This condition is open.

[Separated partitions](priority/ShellPartition.lean) now control the size of each cell and the number of points lost between cells. [Direct distance matchings](priority/IslandForceRankLength.lean) give a [depth bound](priority/GeoTreeDisplay.lean) under additional visibility assumptions. See the [proof map](review/refined-estimates.md#partitions-and-individual-degrees) and the [43-module audit](priority/partition-result.txt).

**An alternative to velocity rigidity.** The [two-pin theorem](priority/RefinementJoined.lean) reduces the limit to `IslandGap` and `PinBound`. We would need two points whose squared distances to the selected core, normalized by the squared distance between them, have uniformly bounded algebraic degree over the rationals. This remains open.

[Joint concentration](priority/ShellJoint.lean) gives a small disk in both embedded coordinates. Under regularity, [length generation](priority/VFlowFinish.lean) bounds the degree of the split field over a bounded sample of squared distances by two. The degree of the sample field over the rationals remains uncontrolled. See the [proof map](review/refined-estimates.md#separated-disks-and-two-pins) and [Lean audit](priority/refinement-result.txt) for the 38-module extension.

The proof uses intermediate results from ThVerg and the [Project 08 arithmetic result](arithmetic/README.md). These results exclude ThVerg’s final planar theorem from their Lean environments. The [proof guide](review/lean-status.md) explains the dependencies and how to reproduce the checks. Axioms and theorem hypotheses are listed separately, so the axiom report alone cannot establish that a proof is complete.

## Earlier solution and attribution

[ThVerg’s Lean submission](https://github.com/lefttosolve2/open-math-agents/pull/330503) for the full planar statement predates the completion of this draft. Its [automated compilation and axiom audit](https://github.com/lefttosolve2/open-math-agents/actions/runs/50729607789/job/156540215996) passed. This project makes no claim of first priority. That automated check concerns the earlier submission alone.

**Separate local verification of ThVerg’s proof.** We [reproduced the proof](prior-check/README.md) using its mathematical body with an explicit statement in place of the challenge import. Lean checked the exact limit $D(n)/n\to+\infty$ and replayed the proof in the kernel. The [final theorem and axiom report](prior-check/result.txt) have no extra mathematical assumptions. This result comes from ThVerg’s argument. The triangle-shape draft below still needs review.

## What to check

The main argument occupies pp. 3–8. The guide on pp. 9–13 maps the dependencies of the 38 supporting chapters. Under a hypothetical linear distance bound, the proof compares an upper count of $O(n^{8/3})$ oriented triangle shapes with a proposed lower count of $n^{11/4-o(1)}$. Shapes here record the three ordered side lengths and an orientation sign, with one sign for a collinear triple.

| Pages | Question for reviewers |
| --- | --- |
| 14–20 | Do the genus-two count and the mixed distance energy bound apply with constants uniform in the configuration? |
| 21–71 | Do the restrictions, resampling and packing arguments preserve the comparison identities? |
| 72–100 | Does the dimension argument control populations that shrink with the scale? |
| 101–133 | Does the rigidity argument give a uniform degree bound for the entire retained set of sites? This is the central reduction for arbitrary real coordinates. |
| 134–146 | Does the decoder bound the error for each fixed pin and place while charging only a bounded number of labels? |

Please identify the chapter, section, and disputed inference in any report. An example that breaks a lemma, a missing hypothesis or a correction is especially useful.

## Review status

**Priyamdalwadi’s review is pending.** The full argument has not undergone independent peer review or full formal verification. A second review found that the global comparison bound cited in Chapter 19 did not give the required local factor. The [correction note](CORRECTIONS.md) gives a counterexample to that inference and the repair using the original labels.

The [original Lean project](formal/README.md) states a [conditional Euclidean conclusion](formal/Erdos657/Euclidean.lean) with [three hypotheses](formal/Erdos657/Reduction.lean). The expanded checks supply the [uniform bound for square values of sextics](arithmetic/SexticApplication.lean) and the [lower count of oriented shapes](priority/TwoJoined.lean). The bounded-degree reduction is the remaining hypothesis on this route.

The paper identifies ideas adapted from [Yifei Wang’s manuscript](https://hexagonmath.org/2612.02041v1) and uses a [uniform result on rational points](https://math.mit.edu/~drew/alpoge-anon-claude/projects/08-uniform-mordell-count/). That external verification covers the arithmetic input. All mathematical references and the earlier proof record are linked in the PDF.

## Rebuilding and attribution

Compile `main.tex` three times with pdfLaTeX to resolve the contents and references. It is a single source file with no external data or shell commands. The supplied PDF was built using TeX Live 2026 with shell escape disabled.

Please cite Priyamdalwadi, *Counting triangle shapes in isosceles-free planar sets*, research draft, 21 December 2026, and link to the version used. The manuscript, LaTeX and original Lean sources are distributed under [CC BY 4.0](LICENSE.md).
