# Counting triangle shapes in isosceles-free planar sets

**A proposed alternative proof of the planar Erdős–Davies conjecture**

Priyamdalwadi · 21 December 2026 · Research draft for public review

**Research assistance from OpenAI Codex.** Priyamdalwadi selected the problem and directed the project. Codex searched the literature, developed the proposed arguments, drafted the manuscript and ran the internal checks.

[Read the paper (PDF)](main.pdf) · [Download the pdfLaTeX source](main.tex) · [Report an issue](https://github.com/priyamdalwadi/erdos-657-triangle-shapes/issues)

This draft addresses [Erdős Problem 657](https://www.erdosproblems.com/657). If every triple among $n$ points in the plane has three different distances, must the number of distinct positive distances divided by $n$ tend to infinity? Collinear triples are included.

**Earlier submission.** [ThVerg’s Lean submission](https://github.com/lefttosolve2/open-math-agents/pull/330503) for the full planar statement predates the completion of this draft. Its [automated compilation and axiom audit](https://github.com/lefttosolve2/open-math-agents/actions/runs/50729607789/job/156540215996) passed. This project makes no claim of first priority. The Lean check concerns that submission alone.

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

**Priyamdalwadi’s review is pending.** The internal checks found no outstanding gap in the arguments examined. The paper has not undergone independent peer review or formal verification. Errors may remain.

The paper identifies ideas adapted from [Yifei Wang’s manuscript](https://hexagonmath.org/2612.02041v1) and uses a [uniform result on rational points](https://math.mit.edu/~drew/alpoge-anon-claude/projects/08-uniform-mordell-count/). That external verification covers the arithmetic input. All mathematical references and the earlier proof record are linked in the PDF.

## Rebuilding and attribution

Compile `main.tex` three times with pdfLaTeX to resolve the contents and references. It is a single source file with no external data or shell commands. The supplied PDF was built using TeX Live 2026 with shell escape disabled.

Please cite Priyamdalwadi, *Counting triangle shapes in isosceles-free planar sets*, research draft, 21 December 2026, and link to the version used. The manuscript and source are distributed under [CC BY 4.0](LICENSE.md).
