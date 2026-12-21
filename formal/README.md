# Lean checks for the triangle-shape argument

**Partial formalization.** The theorem [conditional_multiplier](Erdos657/Euclidean.lean) is conditional on three mathematical hypotheses. The files here do not import another proposed solution or the challenge theorem.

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

### Three inputs still required

See the actual quantifiers in [Reduction.lean](Erdos657/Reduction.lean). Here $C$ is any fixed natural number, $n$ is the size of the set, $q$ counts positive distances, and $t$ counts ordered oriented shapes.

| Hypothesis | What is required | What remains to check |
| --- | --- | --- |
| `CoreReduction` | For all sufficiently large proper real sets with $q\le Cn$, obtain a proper configuration of size at least $n/2$ with no more distances, over a real number field of degree bounded in terms of $C$. | The manuscript's analytic packing, covariance, hierarchy and separation arguments, and the passage to a uniform retained configuration. |
| `SquareUniformity` | Uniformly over real number fields of degree at most $b$, bound the number of inputs at which a squarefree degree-six polynomial takes square values, including zero. | The application of the external uniform point bound, including the smooth genus-two model. |
| `ManyShapes` | For sufficiently large proper sets in those fields with $q\le Cn$, show $n^{27}\le t^{10}$ uniformly in the field. | The geometric energy estimates, entropy identities, simultaneous site labels at finite places and uniform control of the losses. |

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

The last three bullets provide supporting lemmas. They do not discharge the three inputs to the conditional theorem. Consult the [paper](../main.pdf) and [correction notes](../CORRECTIONS.md) for the arguments that still require review.
