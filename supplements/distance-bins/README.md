# When distances share a bin

Research draft for review, 22 December 2026. The PDF contains the proof. This companion includes editable source, the checked Lean statements and a reproducible test of the construction. The draft makes no claim of historical priority. The existing project is [Counting triangle shapes in isosceles-free planar sets](https://github.com/priyamdalwadi/erdos-657-triangle-shapes/tree/1434f59eb8f4ff2492111c498ed24c6c45ec163c).

## Interpretation

An edge is an ordered pair from group A to group B. The comparisons count edges with exactly the same original distance. A bin is a displayed value that can represent several distinct distances. In the geometric example the bin is the integer part of the squared distance. The construction realizes the largest possible factor for disjoint groups from a set of n points. In particular it has many distinct distances. It does not satisfy a uniform linear bound on the number of distances as n increases.

In the limit argument, the displayed values are points of the real line. Each original label contributes one atom of mass 1/n to the first measure, even when its displayed value coincides with another. Each occupied value contributes just one atom to the second measure. The assumptions include a bound on the resulting local difference after allowing a fixed multiplicative factor. The note does not prove such a bound for arbitrary bin maps. It leaves the two open steps of the unrestricted alternative argument for Erdős 657 unchanged.

## Verification scope

- LabelCounts.lean proves the best coefficient over all frequency vectors, the fibre bound, the exact dispersion identity, the finite local estimate and the conditional weak-limit statement.
- LabelColumns.lean proves uniqueness of the integer gaps, range separation and uniqueness of the integer squared lengths for general sorted pairs. The conversion to scaled planar points, the count of crossing pairs and maximization over group sizes are prose arguments in the PDF.
- Erdos657/LocalComparison.lean is an unchanged copy of [the original comparison file](https://github.com/priyamdalwadi/erdos-657-triangle-shapes/blob/1434f59eb8f4ff2492111c498ed24c6c45ec163c/formal/Erdos657/LocalComparison.lean), attributed to Priyamdalwadi's project under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See ORIGINAL-LICENSE.md. The working note and accompanying original materials use the same license to the extent the rights are held. External libraries retain their own licenses.
- verify-log.txt records the compiler reports and LeanChecker replay. All three source files were compiled with warnings treated as errors in a fresh output directory against an existing mathlib cache. The build used Lean 4.34.1 and mathlib d13f23b723b8a846827a245b89c10fc7d3f11612. No fresh network installation was tested.

## Reproduce

With Lean's elan installed, run the following commands in the extracted directory. The initial download requires internet access.

```sh
lake exe cache get
lake build
lake env leanchecker -v Erdos657.LocalComparison LabelCounts LabelColumns
python check_columns.py
```

The last command requires only Python 3.10 or newer and the standard library. It rewrites column-checks.csv. It computes all squared lengths as integers with a shared denominator of 4 raised to the power n. The occupied bin follows by integer division. The tests cover all 496 positive splits with total size 2 through 32 and the three equal splits with totals 64, 128 and 256. The first two columns give group sizes. The required factor equals pairs_squared divided by the product of bins and exact_energy.

To regenerate the PDF on Windows, install ReportLab 4 and run `python make_note.py erdos-657-distance-bins.pdf` with Georgia and Segoe UI installed. The layout uses embedded subsets of the local fonts.
