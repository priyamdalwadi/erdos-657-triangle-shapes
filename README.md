# Counting triangle shapes in isosceles-free planar sets

**A proposed alternative proof of the planar Erdős–Davies conjecture**

Priyamdalwadi · 21 December 2026 · Research draft for public review

**Research assistance from OpenAI Codex.** Priyamdalwadi selected the problem and directed the project. Codex searched the literature, developed the proposed arguments, drafted the manuscript and ran the internal checks.

[Read the paper (PDF)](main.pdf) · [LaTeX source](main.tex) · [Lean proof index](LEAN.md) · [Verification archive](review/erdos657-lean-expanded.zip) · [Corrections](CORRECTIONS.md) · [Report an issue](https://github.com/priyamdalwadi/erdos-657-triangle-shapes/issues)

This draft addresses [Erdős Problem 657](https://www.erdosproblems.com/657). If every triple among $n$ points in the plane has three different distances, must the number of distinct positive distances divided by $n$ tend to infinity? Collinear triples are included.

## Chapter 19 supplement

[**When distances share a bin** (3-page PDF)](supplements/distance-bins/erdos-657-distance-bins.pdf) · [Proofs and reproduction instructions](supplements/distance-bins/) · [Download the complete supplement](review/erdos-657-distance-bins-research.zip)

The [Chapter 19 correction](CORRECTIONS.md) counts each distinct distance even when several share one recorded value. What happens if we count each recorded value only once but still compare edges by exact length? For $s$ distinct distances occupying $b$ bins, the sharp factor over all frequency vectors is $s/b$. Two columns of points with rational coordinates can attain a factor of $\lfloor n^2/4\rfloor$.

The supplement includes [499 exact test cases](supplements/distance-bins/column-checks.csv) and a [Lean verification log](supplements/distance-bins/verify-log.txt). The examples have quadratically many distances. Both open steps in the unrestricted argument remain.

## What Lean verifies

**The triangle-shape proof is complete for coordinates in real number fields of bounded degree.** For each degree bound $b$ and natural number $C$, [`bounded_field`](priority/BoundedField.lean) gives a single threshold above which every such isosceles-free set of $n$ points determines more than $Cn$ distances. The field may vary with the configuration. This includes all sets with rational coordinates.

**The special case extends beyond field-valued coordinates.** The same conclusion holds if an invertible affine map sends the points into $K^2$. It also holds if one common nonzero scale sends the squared distances of at least $n^2/M$ ordered pairs into $K$, for fixed $M>0$. The [proof map](review/refined-estimates.md#from-one-pin-to-a-common-coordinate-field) explains how three equal-length displacements recover the Euclidean metric and how three noncollinear points give the affine coordinates.

The [single-point result](priority/AffinePin.lean) requires just one point with at least $n/A$ such neighbors, provided each of their distances occurs on at least $n/B$ ordered pairs for fixed $A,B>0$. Whether such a point must exist in a hypothetical counterexample is open. [The Lean audit](priority/affine-result.txt) shows the three special cases and the conditional implications for the unrestricted limit.

**The unrestricted alternative proof still has two gaps.** The [latest theorem](priority/VisibilityJoined.lean) states exactly what it assumes. The [proof map](review/refined-estimates.md#graph-exclusion-under-a-projection-bound) explains the quantifiers. Earlier stages give other sufficient conditions, including the [velocity estimate](priority/GeometryJoined.lean) and [a test from one point](priority/PartitionJoined.lean).

| Step | What Lean proves | What remains |
| --- | --- | --- |
| Uniform packing | [Packing theorem](priority/TurnFinish.lean) | Complete |
| Local arithmetic and triangle counting | [Lower bound on triangle shapes](priority/TwoJoined.lean) | Complete |
| Graph exclusion | [Diffuse samples](priority/BandDiffuse.lean) and [samples with a uniform lower bound on the sum projection](priority/LayoutGraph.lean) | Exclude [persistent near cancellation](priority/LayoutRemaining.lean) in a nested two-disk configuration. |
| Field degree | [Recovery from exact predictions](priority/VFlowExactRecover.lean) and [a projection criterion](priority/VFlowExactShadow.lean) | Prove enough exact predictions between embeddings or enough projections of bounded algebraic degree. |

The [latest transcript](priority/visibility-result.txt) includes a combined kernel replay of 174 modules covering 1,423 declarations. The replay checks the arguments of the conditional theorems. Their remaining hypotheses are printed separately.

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
