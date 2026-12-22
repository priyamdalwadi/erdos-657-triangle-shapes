# Erdős–Davies 657 · Lean verification

Priyamdalwadi · Counting triangle shapes in isosceles-free planar sets

[Start with the proof status and reproduction guide](review/lean-status.md).

This index distinguishes the original triangle-shape argument from a statement check using ThVerg's earlier solution. The triangle argument proves the bounded-degree case and extends to sets with a fixed positive fraction of their squared distances, counted by ordered pairs, in one scaled field of bounded degree. The diffuse case of graph exclusion is proved. The unrestricted argument requires a two-disk exclusion and a uniform estimate for large distance classes. A separate sufficient condition on the labels seen from a single site also remains open. The separate statement check proves the conjunction of the three original hypotheses, using the earlier planar result for two of them.

| Read | Purpose |
| --- | --- |
| [Geometric reduction](priority/GeometryJoined.lean) and [audit](priority/geometry-result.txt) | Inspect the two open hypotheses and replay of 95 modules. |
| [Diffuse graph exclusion](priority/BandDiffuse.lean) and [island concentration](priority/BandConcentration.lean) | Check how successive disk population tests force an obstruction to concentrate. |
| [Small distance classes](priority/DriveSparse.lean) and [coordinate fields](priority/DriveNextVelocity.lean) | Check the decay and transcendence-degree estimates for regular rows. |
| [Affine coordinates](priority/AffineAvoid.lean), [dense pairs](priority/AffineDense.lean) and [one pin](priority/AffinePin.lean) | Check the three extensions of the bounded-degree theorem. |
| [Conditional limits](priority/AffineJoined.lean) and [audit transcript](priority/affine-result.txt) | Inspect the missing single-pin hypothesis and the alternative graph and local progress hypotheses. |
| [Two separated populations](priority/IsleZoom.lean), [graph estimate](priority/GridRankCapture.lean) and [local progress](priority/FluxTest.lean) | See the additional estimates and the hypotheses they still require. |
| [Uniform bounded-degree result](priority/BoundedField.lean) and [kernel transcript](priority/span-result.txt) | Check the unconditional theorem for real number fields of bounded degree. |
| [Span reduction](priority/SpanJoined.lean) and [reduction transcript](priority/span-result.txt) | Inspect the graph test on two cases and the velocity test on a bounded-dimensional space. |
| [Graph argument](priority/TubeCase.lean), [velocity argument](priority/SpecFinish.lean) and [supporting calculations](priority/motion-result.txt) | Check which bounds are proved for the two remaining inputs. |
| [Two-input theorem](priority/TwoJoined.lean) and [local proof transcript](priority/atom-result.txt) | Inspect the parameter-free shape theorem and the two geometric hypotheses on the limit. |
| [Motion count](priority/AlphaFew.lean) and [incidence transcript](priority/alpha-result.txt) | Inspect both orientations, the hyperbola argument and the pinning calculation. |
| [Lifting theorem](priority/LiftJoined.lean) and [residue transcript](priority/lift-result.txt) | Inspect the graph, stress and single-prime cardinality hypotheses. |
| [Array theorem](priority/FlexJoined.lean) and [array transcript](priority/flex-result.txt) | Check how packing supplies simultaneous approximations. |
| [Class theorem](priority/ClassJoined.lean) and [class transcript](priority/class-result.txt) | Inspect the remaining graph, stress and approximate residue-class estimates. |
| [Scale theorem](priority/LeadJoined.lean) and [leading scales transcript](priority/leading-result.txt) | Inspect the two simultaneous scales and the three remaining inputs. |
| [Refinement theorem](priority/BranchJoined.lean) and [local transcript](priority/branch-result.txt) | Inspect the proof of finite termination and the condition for one simultaneous refinement. |
| [Packing application](priority/ThreeJoined.lean) and [packing transcript](priority/packing-result.txt) | Check the packing proof and inspect the three remaining geometric and local inputs. |
| [Shared incidence estimate](priority/RichJoined.lean) and [its transcript](priority/rich-result.txt) | Inspect the four remaining estimates after the common incidence bound is proved using an intermediate lemma of ThVerg. |
| [Proof map](review/refined-estimates.md) and [five-input version](priority/Refined.lean) | Trace each of the original steps to its new sufficient estimates. |
| [Original joined theorem](priority/Joined.lean) and [its transcript](priority/joined-result.txt) | Inspect the four remaining assumptions and the minimum-distance limit. |
| [Arithmetic proof](arithmetic/SexticApplication.lean) and [its transcript](arithmetic/result.txt) | Check square uniformity over real fields of bounded degree. |
| [Finite estimates](priority/FiniteFrontier.lean) and [their transcript](priority/finite-result.txt) | Check the progression and incidence inputs with the earlier planar conclusion excluded. |
| [Statement audit](priority/Diagnostic.lean) and [its transcript](priority/diagnostic-result.txt) | Inspect the logical consequences of the earlier solution. |
| [Main Lean project](formal/README.md) and [its transcript](formal/result.txt) | Rebuild the 84 source modules and inspect their 499 audited results. |

## Rebuild from the archive or a clone

[Download the verification archive](review/erdos657-lean-expanded.zip) and extract it into an empty workspace. The archive includes a manifest of SHA-256 hashes. Run `sha256sum -c SHA256SUMS.txt` from the extracted directory to check its contents. The SHA-256 of the ZIP itself is `bea71ecbd8bbe780dbb7aadfcd3511a2a978028e9f964ac735002573095e4236`.

Alternatively, run the following command from an empty workspace.

```sh
git clone https://github.com/priyamdalwadi/erdos-657-triangle-shapes.git erdos657
```

In either layout, the workspace contains `erdos657/formal`, `erdos657/arithmetic`, `erdos657/priority` and `erdos657/review`. The scripts use a sibling directory, `tmp/`, for external data and builds. Follow the [prerequisites and commands](review/lean-status.md#evidence-and-reproduction) from this workspace. The archive and repository omit compiled objects, mathlib, the earlier submission and the external proof export. The guide identifies the external sources by links and hashes.

Codex assisted with research and Lean verification. Original materials are available under [CC BY 4.0](LICENSE.md). The referenced projects retain their own authorship and terms.
