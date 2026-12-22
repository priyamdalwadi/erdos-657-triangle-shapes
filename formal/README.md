# Lean checks for the triangle-shape argument

**Partial formalization of the manuscript.** The original [reduction](Erdos657/Reduction.lean) takes three arguments. Separate Lean checks now supply the arithmetic and shape arguments. The core argument has been reduced to two geometric inputs. See the [status and dependencies](../review/lean-status.md) before interpreting the results.

The library in this folder uses only mathlib. The [finite estimates](../priority/FiniteFrontier.lean) additionally use a restricted prefix of ThVerg's earlier work. The [statement audit](../priority/Diagnostic.lean) is a separate experiment with the full earlier theorem.

The [proof map](../review/refined-estimates.md) describes the packing, chart, velocity and local arguments in this library. The [joined proof](../priority/ThreeJoined.lean) supplies the shared incidence estimate using another lemma of ThVerg and proves packing. The [two-input theorem](../priority/TwoJoined.lean) supplies the local construction and the lower bound on shapes. Graph exclusion and the stress bound appear explicitly. The [span reduction](../priority/SpanJoined.lean) restricts the graph test to two cases and uses a bounded-dimensional velocity test. Both tests remain open. [BoundedField](../priority/BoundedField.lean) proves the uniform result for proper sets over real number fields of bounded degree without either test. The [affine and single-pin extensions](../review/refined-estimates.md#from-one-pin-to-a-common-coordinate-field) give stronger special cases. The [conditional limits](../priority/AffineJoined.lean) state exactly what remains open.

## Reproduce the checks

Use Lean 4.33.1 with the committed Lake manifest. The mathlib revision is [0df444a3](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). From this directory, with Lean and Lake available through elan, run

```sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true Audit.lean
lake env leanchecker -v Erdos657
```

[Audit.lean](Audit.lean) prints axiom dependencies. The expected list for each result is a subset of `propext`, `Classical.choice` and `Quot.sound`. The last command asks Lean's kernel to replay this project's declarations relative to their imports. It uses the same kernel and does not recheck all of mathlib or constitute independent peer review. Mathematical assumptions passed as theorem parameters will **not** appear in the axiom list.

## What the conclusion says

For a finite set $P$ in the Euclidean plane, require that distances from each point to all the points be injective. This includes the pin itself with distance zero and rules out equally spaced collinear triples. The set of positive distances is the image of the ordered off-diagonal pairs under ordinary Euclidean distance.

The [Euclidean module](Erdos657/Euclidean.lean) proves that passing to Cartesian coordinates and squaring preserves this hypothesis and the distance count. It also turns eventual lower bounds for every integer multiplier into a single nondecreasing real function $f(n)$ tending to infinity with $|P| f(|P|)\le D(P)$.

### Three original inputs

See the actual quantifiers in [Reduction.lean](Erdos657/Reduction.lean). Here $C$ is any fixed natural number, $n$ is the size of the set, $q$ counts positive distances, and $t$ counts ordered oriented shapes.

| Hypothesis | What is required | What remains to check |
| --- | --- | --- |
| `CoreReduction` | For all sufficiently large proper real sets with $q\le Cn$, obtain a proper configuration of size at least $n/2$ with no more distances, over a real number field of degree bounded in terms of $C$. | [Packing](../priority/TurnFinish.lean) is proved. [Regular charts](Erdos657/Derivative.lean) and [velocity rigidity](Erdos657/Perturb.lean) remain. The field and retained-configuration argument is checked. |
| `SquareUniformity` | Uniformly over real number fields of degree at most $b$, bound the number of inputs at which a squarefree degree-six polynomial takes square values, including zero. | [Checked on Lean 4.34.1](../arithmetic/README.md) using an affine point count. |
| `ManyShapes` | For sufficiently large proper sets in those fields with $q\le Cn$, show $n^{27}\le t^{10}$ uniformly in the field. | [PlaceInput](Erdos657/Places.lean) remains. Both energy estimates have been checked with the finite prefix. |

The exponent $27/10$ is strictly between $8/3$ and $11/4$. On the retained set the linear distance constant increases to at most $2C$.

## Verified parts

* [Heron](Erdos657/Heron.lean) proves the determinant identity, recovery of a quotient from the orientation and squared lengths, and squarefreeness of the sextic for a permitted triple of neighbors. An injection from admissible abscissas to affine solutions explains the required point count.
* [Counting](Erdos657/Counting.lean) and [Shapes](Erdos657/Shapes.lean) prove the triple count and sum it over all base lengths. Under the square-value bound $B$ for the field, every finite configuration satisfies

$$
\bigl(\max(0,t-12q^2)\bigr)^3\le 8Bq^8.
$$

* [Reduction](Erdos657/Reduction.lean) uses this estimate to give the explicit cap $n\le ((24^3+64B) C^8)^{10}$ whenever $q\le Cn$ and $n^{27}\le t^{10}$ hold on the same set. It then proves the conditional planar statement.
* [LocalComparison](Erdos657/LocalComparison.lean) proves the finite inequality in Chapter 19, §5 and its limit for fixed closed output sets, assuming convergence of the edge, comparison and label measures in the stated senses. Several original labels may have the same output.
* [Rigidity](Erdos657/Rigidity.lean) covers reconstruction from three anchors, agreement on rich classes, the midpoint identity, the field-degree consequence of finite packing with separation, and the factor two for Cartesian coordinates.
* [Displacements](Erdos657/Displacements.lean) proves the numerical contraction and the $11/4$ entropy estimate with explicit losses given the pair, energy, chain rule and repetition hypotheses. [Erasure](Erdos657/Erasure.lean) proves the prediction inequality, the finite cost of failures for each pin summed over all places, and the conversion from an entropy estimate with total loss at most $(\log n)/20$ to the threshold $n^{27}\le t^{10}$.

* [The finite interface](Erdos657/Frontier.lean) connects the geometry, energy and coding estimates. [Perturb](Erdos657/Perturb.lean) replaces the secant estimate by a rigidity statement at one configuration.
* [Bsg](Erdos657/Bsg.lean), [Growth](Erdos657/Growth.lean) and [Scale](Erdos657/Scale.lean) give the additive energy estimate from quantitative difference growth. [Mixed](Erdos657/Mixed.lean) derives the other energy estimate from a finite incidence inequality. [Subadditivity](Erdos657/Subadditivity.lean) supplies the missing entropy calculation.
* [Sites](Erdos657/Sites.lean), [Index](Erdos657/Index.lean) and [Places](Erdos657/Places.lean) connect local predictions and their failure rates to recovery. [ComplexField](Erdos657/ComplexField.lean) and [Units](Erdos657/Units.lean) prove the uniform bound on the residual number of choices.

The additional checks and their source dependencies are documented in [the review](../review/lean-status.md).
