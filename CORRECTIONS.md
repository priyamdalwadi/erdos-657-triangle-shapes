# Changes following the geometric review

This note compares the current [paper](main.pdf) with [the previous public draft](https://github.com/priyamdalwadi/erdos-657-triangle-shapes/tree/4a1a6268096cc119433772062c68a89ff21f651b). Chapter and page numbers are unchanged.

## Chapter 19, pp. 72–74

The [previous inference](https://github.com/priyamdalwadi/erdos-657-triangle-shapes/blob/4a1a6268096cc119433772062c68a89ff21f651b/main.tex#L2216-L2223) cited a global comparison inequality. That bound only gives $p_E^2\le C Q(E\times E)$ for a cell pair $E=A\times B$ of probability $p_E$. The argument needs the potentially much smaller factor $\lambda(I)$ for an interval $I$ covering the lengths between the cells.

**Why the distinction matters.** Take $\mu$ uniform on the unit disk. Write $h_E(s)$ for the unnormalized density of lengths of independent pairs restricted to $E$. On $[0,2]$ take $\lambda(ds)=2s\,ds$, $w(s)=2s(1+|s-1|^{-1/2})$ and

$$
Q(E\times F)=\int_0^2 h_E(s)h_F(s)\,\frac{ds}{w(s)}.
$$

This measure is obtained by independently drawing two pairs conditional on their common length $s$ and mixing with density $h_{\rm all}^2/w$. Every pinned density $g_z(s)$ is at most $2s$ by polar coordinates. Thus $\lambda$ dominates the pinned laws, and the three-slot density $g_z(|x-y|)/w(|x-y|)$ relative to $\mu^3$ is at most one. Cauchy–Schwarz gives the global bound with $C=\int_0^2 w(s)\,ds$.

For squares of side $r$ centered at $(-1/2,0)$ and $(1/2,0)$, take $I=[1-10r,1+10r]$. Then $p_E$ has order $r^4$ and $h_E$ is at most a constant times $r^3$, since each circle cuts an arc of length $O(r)$ in the second square. On this interval $1/w=O(\sqrt r)$. Consequently $Q(E\times E)=O(r^{15/2})$ while $p_E^2/\lambda(I)$ has order $r^7$. The example disproves the implication from those measure bounds alone. It does not give finite configurations contradicting the conjecture.

**Repair.** At fixed scale choose the actual weak limit of measures giving mass $1/n$ to each original positive distance. If $e_d$ counts the finite ordered edges in $E$ labeled $d$, then

$$
\left(\frac{\sum_d e_d}{n^2}\right)^2
\le \frac{\#\{d:e_d>0\}}{n}\,\frac{\sum_d e_d^2}{n^3}
\le \lambda_n(I)\,Q_n(E\times E).
$$

Cell boundaries are null, so the edge and comparison masses converge. The closed-set inequality for $I$ gives the desired local factor. [LocalComparison.lean](formal/Erdos657/LocalComparison.lean) proves this step under the stated convergence hypotheses. Chapter 19 now counts reversing motions on the finite sets before passing to the limit. The cutoff in the incidence estimate concerns the two selected match families.

### What if several distances share a recorded value?

The [supplement to Chapter 19](supplements/distance-bins/erdos-657-distance-bins.pdf) quantifies how the bound changes if each occupied bin contributes just one atom while the comparison count still uses exact lengths. The [Lean proof](supplements/distance-bins/LabelCounts.lean) gives the optimal finite factor and a sufficient condition for passing to the limit. The corrected manuscript keeps the original labels throughout.

## Other clarifications

* **Chapters 14–15.** The bounded-count estimate points to Chapter 8. The argument distinguishes a diffuse part on a complex circle from a second point atom. An unused assertion about conditional laws has been removed.
* **Chapter 16.** The positive-mass event may depend on the individual list. Its mass has a uniform lower bound.
* **Chapter 18.** The previous text announced a stronger coordinate selection estimate whose proof was omitted. Equation (4) now records the representative estimate used to prove the required row bound (5).

## Review still needed

The [expanded Lean checks](review/lean-status.md) supply the arithmetic theorem and the lower bound on oriented shapes. The bounded-degree reduction still requires [graph exclusion and velocity rigidity](priority/SpanJoined.lean). The limiting arguments behind uniform separation of embeddings and the simultaneous recovery of directions deserve particular attention.
