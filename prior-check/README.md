# A local check of ThVerg’s earlier proof of Erdős Problem 657

**Result.** The [earlier submission by ThVerg](https://github.com/lefttosolve2/open-math-agents/pull/330503) supplies the proof of the positive answer in this check. The final Lean theorem here is

$$
\lim_{n\to\infty} \frac{D(n)}{n}=+\infty.
$$

Here $D(n)$ is the least number of distinct positive Euclidean distances on an $n$-point set in the plane whose every triple has three unequal sides. Equally spaced collinear triples are forbidden. See [the printed statement, definitions and axiom report](result.txt).

This is a reproduction of earlier work. Its conclusion does not verify the [triangle-shape manuscript](../main.pdf). The latter has its own [conditional formalization](../formal/README.md). No priority is claimed here.

## What was checked

1. The source is [ThVerg’s proof at commit a54e933](https://github.com/lefttosolve2/open-math-agents/blob/a54e93325ec039af055f540cb08535eec0e81702/proofs/Erdos657.erdos_657.lean). Its first line imports the formal challenge. Its last line compares the result with the type of that challenge. The [preparation script](prepare_check.py) replaces both lines, preserving the 521,978 bytes of mathematical source between them. The new header imports only mathlib and supplies the plane, the distance set, the count and the forbidden-triple predicate. The replacement conclusion spells out the desired bound using ordinary distance, injectivity at each pin and ordered off-diagonal pairs. There is no import of the challenge or its placeholder.
2. In that environment, ThVerg’s theorem `Nr.Cr.ke.x` yields a single function $f(n)\to+\infty$ such that every admissible $n$-point set determines at least $nf(n)$ distances. The wrapper proves the necessary implication from injectivity at every pin.
3. [Minimum.lean](Minimum.lean) proves equivalence with the three-side condition. The points $(3^i,0)$ for $0\le i<n$ give a feasible set for every $n$. In an equality $3^i+3^j=2\cdot3^k$ neither exponent can exceed $k$, so equality forces both to be $k$. The set of counts is therefore nonempty, its natural-number infimum is attained, and the multiplier bound implies the stated limit.
4. [Bridge.lean](Bridge.lean) applies the preceding implication to the result of step 2. The theorem `Minimum657.erdos_davies_657` has no mathematical hypotheses. The printed axiom list contains only `propext`, `Classical.choice` and `Quot.sound`. The three inputs to the triangle-shape argument are absent from the theorem.

The compilation of the earlier proof emitted warnings about large exponents and reducibility, as well as diagnostics from tactic attempts. It finished successfully. LeanChecker then successfully replayed the declarations of CheckPrior, Minimum and Bridge relative to their imports. This uses Lean’s own kernel. It does not independently rebuild mathlib. These checks concern formal validity relative to Lean and the imported library. They do not constitute a decision by a submission tracker or journal.

## Reproduce the check

Use the [pinned Lean and mathlib versions](../formal/README.md). Start with a clean checkout. The source of the earlier proof is not redistributed here.

1. Create `prior-check/work/` and save the exact [raw submitted file](https://raw.githubusercontent.com/lefttosolve2/open-math-agents/a54e93325ec039af055f540cb08535eec0e81702/proofs/Erdos657.erdos_657.lean) there as `ThVerg-review.txt`. The [GitHub blob API](https://api.github.com/repos/lefttosolve2/open-math-agents/git/blobs/57ee2a7aa0c8b026be77edf00cff4bf819527c18) also supplies the bytes as base64. Preserve line endings. Review the source before running Lean on it.
2. From the repository's `formal` directory, run these commands with Python 3, Lean and Lake available.

```sh
lake exe cache get
lake build
python ../prior-check/prepare_check.py
lake env lean -j4 -s65536 -R ../prior-check/work -o .lake/build/lib/lean/CheckPrior.olean ../prior-check/work/CheckPrior.lean
lake env lean -DwarningAsError=true -R ../prior-check -o .lake/build/lib/lean/Minimum.olean ../prior-check/Minimum.lean
lake env lean -DwarningAsError=true -R ../prior-check -o .lake/build/lib/lean/Bridge.olean ../prior-check/Bridge.lean
lake env leanchecker -v CheckPrior
lake env leanchecker -v Minimum
lake env leanchecker -v Bridge
```

| File | SHA-256 |
| --- | --- |
| Original 522,091 bytes | `2ce8c098a9e4cb717e892c69e7edc7bc8e9d3cc0c18e66575ea18c48af840d99` |
| Original lines 2–4815 | `7385dd1058ccb75d8b7fe3a4cf7703cc88394f73b28085a2c1eb7891f9ebc8d7` |
| Generated CheckPrior.lean | `b2fab47ca8b5a294656a09025a4a62bde9ff7feddac343f65ea41e98a9301397` |
