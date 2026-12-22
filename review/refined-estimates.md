# Lean proof map for the triangle-shape argument

The [geometric reduction](../priority/GeometryJoined.lean) proves the limit under two explicit hypotheses. The [diffuse case](#the-diffuse-graph-case) is proved. The remaining estimates concern [two concentrations](#the-remaining-concentration-case) and [velocity rigidity](#what-remains-in-velocity-rigidity).

The [two-input theorem](../priority/TwoJoined.lean) proves the limit given graph exclusion and the stress bound. The common incidence estimate, uniform packing, the local construction and the shape lower bound are proved. The [arithmetic proof](../arithmetic/SexticApplication.lean) is also complete. The two remaining inputs both concern the reduction to a real field of bounded degree.

The [refined theorem](../priority/Refined.lean) is conditional. It uses the [original reduction](../priority/Joined.lean) and proves the limit for the actual minimum once the estimates below are supplied. The change from four arguments to five reflects the splitting of the chart and local problems, which now share one input.

| Original step | Lean implication | Inputs to the five-estimate theorem |
| --- | --- | --- |
| Uniform packing | [packing_of_residual](../formal/Erdos657/Packing.lean) | ResidualBound |
| Regular charts | [regular_of_incidence](../formal/Erdos657/ChartsExtension.lean) | SmallIncidence and GraphExclusion |
| Velocity rigidity | [velocity_of_stress](../formal/Erdos657/VelocityStress.lean) | StressGap |
| Local measurements | [place_of_incidence](../formal/Erdos657/LocalSitesBatches.lean) and [high_of_regions](../formal/Erdos657/LocalSitesRegions.lean) | SmallIncidence and RegionInput |

Each row is a sufficient implication. The estimates need not be necessary. A conditional implication can have only the usual Lean axioms even while its mathematical hypotheses remain open.

## Proved shared estimate on Lean 4.34.1

[RichJoined.lean](../priority/RichJoined.lean) instantiates `SmallIncidence` and leaves **ResidualBound, GraphExclusion, StressGap and RegionInput** as explicit parameters. [The transcript](../priority/rich-result.txt) records both theorem types and the replay. The result still requires all four remaining arguments.

This version uses a further intermediate estimate of ThVerg, `Nr.Cr.Aq.rH`. For two proper sets of size $n$ sharing a distance list of size at most $Cn$, take a family $F$ of direct isometries, each matching at least $n/R$ points, with $0<R<n$. For large $n$ we use $|F|^8\le nR^{60}$. The [driver](../priority/verify_joined.py) takes lines 2350 through 2388 from the prepared source, with their scope declarations, separately from the finite prefix. The SHA-256 of the generated `RichTools.lean` is `d0f807ae483e926f4797f0af81fb3dcf0dcf94027b040394c911004be7e84cab`. The five-input version omits this extension.

1. [RichBudget](../priority/RichBudget.lean) bounds the number of motions at any fixed positive match density and controls concentrations on lines and circles.
2. [RichClean](../priority/RichClean.lean) removes pairs on exceptional affine maps, including direct and reflected motions. For any fixed $k,W$, all sufficiently large populations admit the required estimates for every $m$ with $n\le km$. At most $n^2/W$ ordered pairs are removed when $W>0$.
3. [RichTwo](../priority/RichTwo.lean) applies the finite incidence theorem to two charts. Changing the sign of the target also covers translations. For any surviving set $L$ with $|L|\le(2m)^2$, the number of motions hitting it twice is at most $4\cdot1016868\,m|L|$.
4. [RichPlane](../priority/RichPlane.lean) transfers the calculation back to the coordinate field. A removed pair and a second, different source determine at most one motion with two matches. The distance from the first target determines the second target by properness.
5. [RichIncidence](../priority/RichIncidence.lean) chooses $k=8\cdot1016868(W+1)$, $J=k^2$ and $m=\lfloor n/k\rfloor+1$. Every counted motion has two distinct surviving matches. The exceptional set of motions is chosen before the test populations and match sets.

## What is checked for packing

Take a list $I$ of normalized arrays $(A_i,B_i)$ on $U$. Write $u_i,v_i$ for the residuals after subtracting the respective means over the list at each point. For a family of scalar functions $u$, define

$$M(u)=\sum_{x,y\in U}\left|\sum_{i\in I} u_i(x)\overline{u_i(y)}\right|.$$

[Finite sublist extraction](../formal/Erdos657/PackingExtraction.lean) simultaneously makes $M(u)$ and $M(v)$ at most $\epsilon |I||U|^2$ on a long enough sublist, with the means recomputed on that sublist. A large subsum gives a split into two pieces with a definite drop in total variance. A binary tree bounds the number of indices that can disappear into short leaves. The length threshold is uniform in the number of sites.

The intermediate estimate **ResidualBound** asks that both small masses force

$$\sum_{i,x,y}|u_i(x)v_i(y)+v_i(x)u_i(y)|\le\eta |I||U|^2$$

for all sufficiently large admissible configurations. For every $\eta>0$ we may choose a new $\epsilon>0$.

The [length-label estimate](../formal/Erdos657/PackingLength.lean) uses injectivity of each pinned row. The [three-point identity](../formal/Erdos657/PackingTensor.lean) bounds twice the product of the two residual $\ell^1$ norms by three times the absolute mass of their symmetric tensor. The [projection estimate](../formal/Erdos657/PackingProjection.lean) then controls the variance of each coordinate. [PackingCost](../formal/Erdos657/PackingCost.lean) and [PackingNet](../formal/Erdos657/PackingNet.lean) turn those bounds into the required uniform packing code.

Two further results address the residual estimate. [PackingEnergy](../formal/Erdos657/PackingEnergy.lean) bounds tests over motions with many matches. [PackingMotion](../formal/Erdos657/PackingMotion.lean) controls the effect of subtracting the means and proves the two-order product inequality. They are separate checked lemmas. The remaining use of large motions is discussed below.

## The shared geometric estimate

[SmallIncidence](../formal/Erdos657/LocalSitesBatches.lean) allows one exceptional set of motions of size at most $n^3/W$. On disjoint site sets $U,V$, take two subsets $A,B$ of $U\times V$ with $J(|A|+|B|)\le n^2$. Count the remaining motions having a forward match in $A$ and a reverse match in $B$. The required bound is $n(|A|+|B|)/W$. For each $C,W$ the same $J$ and size threshold must work uniformly. The exceptions are fixed before selecting $U,V,A,B$.

The checked deduction uses a [median split](../formal/Erdos657/LocalSitesMedian.lean) in place of a limit of ranks. In the aligned case, [the two pinned bins at the upper point](../formal/Erdos657/LocalSitesOrder.lean) have sum within three of a function of the length. Each length allows at most seven sums, and properness fixes the other point. A large level set therefore exists. The orders on a constant-sum level set are reversed.

In the opposite-order case, [LocalSitesTurn](../formal/Erdos657/LocalSitesTurn.lean) assigns equal-length comparisons to motions. A single reverse match restricts all forward source bins to a range of width six. Write $p_g,q_g$ for the numbers of forward and reverse matches and let $m$ bound the size of one source bin. [LocalSitesRich](../formal/Erdos657/LocalSitesRich.lean) and [LocalSitesSparse](../formal/Erdos657/LocalSitesSparse.lean) give, for $K\ge2$,

$$\sum_g p_g q_g\le\sum_{p_g+q_g\le K}p_gq_g+
4n^3/K+2\sqrt{13m n^5}.$$

Only the first sum on the right needs an incidence bound. Grouping by the difference of two pinned bins gives 13 possible shifts. The exceptional set is charged once. [ChartsExtension](../formal/Erdos657/ChartsExtension.lean) extends the split embedding after adjoining $i$ and uses the same result for the chart problem without assuming finite degree over $\mathbb Q$.

## New finite estimates for packing

The results in this section reduce **ResidualBound** to **FewFailures**. The [intermediate theorem](../priority/PackingJoined.lean) and [its transcript](../priority/packing-result.txt) record the remaining assumptions.

* [RichLocal](../priority/RichLocal.lean) counts any set $S$ of equal-length comparisons with distinct sources and at most $H$ comparisons per direct motion. Suppose both matches must belong to a prescribed set $L$. For each positive integer $W$ and all sufficiently large populations,
$$
W|S|\le H\left(8134945 n^3+4067472 W |L|\lfloor\sqrt{|L|}\rfloor\right).
$$
The set $L$ can be chosen separately for each sample. [RichSample](../priority/RichSample.lean) sums this estimate and uses Cauchy–Schwarz twice to control the mean of $|L|^{3/2}$ by the three-quarters power of the second moment.
* [FiniteTilt](../priority/FiniteTilt.lean) works with bounded, centered, unit-variance functions on a finite uniform space. It uses a common sample of $t$ independent draws with replacement, and a small positive parameter $d$. Write $A=td^2$. For $A\ge200000$, pairs of correlation at least $0.45$ have probability at least $e^{-0.704A}/2$ of joint selection. For correlation at most $0.01$, the probability is at most $e^{-0.969A}$. The proof uses finite sums and exponential bounds.
* [TestScale](../priority/TestScale.lean) and [RichFeatures](../priority/RichFeatures.lean) combine these facts. Ordered matches can carry separate features in the two roles. Given bounded multiplicity $H$, a fixed feature bound and any $\eta>0$, there is a $\delta>0$ such that at most $\eta n^3$ comparisons can have correlation at least $0.45$ when at most $\delta n^4$ ordered pairs of features have correlation above $0.01$. The threshold is uniform in the feature dimension.
* [RichComplex](../priority/RichComplex.lean) converts a complex vector into a real sample by selecting one entry and adding its real and imaginary parts with independent signs. It controls the number of exceptional pairs using the total squared norm of the Gram entries.
* [TensorMass](../priority/TensorMass.lean) controls the squared Gram sum of products of coordinate columns by the absolute Gram sum of one factor. [TensorScale](../priority/TensorScale.lean) gives the exact two-coordinate energy identity and the estimate on the product of the diagonal masses under a stated error bound.
* [RichTensor](../priority/RichTensor.lean) constructs the complex vectors for both roles. [RichMatches](../priority/RichMatches.lean) proves the sparse correlation estimate for the residuals. [RichAgreement](../priority/RichAgreement.lean) gives a sufficient test in terms of the two edges and the two matches.
* [TensorBalance](../priority/TensorBalance.lean) bounds the error in the product of the coordinate energies for normalized arrays. [TensorRatio](../priority/TensorRatio.lean) bounds the scaling needed to balance the two coordinates. [TensorDense](../priority/TensorDense.lean) counts the edges with large residual tensor energy. [RichScale](../priority/RichScale.lean) and [RichDense](../priority/RichDense.lean) convert those into marked edges with room for an error in the match estimate.
* [TensorPairs](../priority/TensorPairs.lean) and [RichFailure](../priority/RichFailure.lean) count comparisons in both orders. [RichPacking](../priority/RichPacking.lean) combines the upper and lower counts and gives a conditional proof of packing.

### The precise remaining count for packing

Fix $m=|I|$ and write $u_i,v_i$ for the residuals after multiplying the first coordinate by $\sqrt t$ and the second by $1/\sqrt t$. This leaves $R_i(x,y)=u_i(x)v_i(y)+v_i(x)u_i(y)$ unchanged. Define
$$
d_i(x)=|u_i(x)|^2+|v_i(x)|^2,\qquad
D(x)=\sum_i d_i(x)+\lambda m,\qquad H(x,y)=\sum_i|R_i(x,y)|^2 .
$$
The positive allowance $\lambda$ and threshold $c$ are specified in the code. An ordered edge $xy$ with $x\ne y$ is marked only when
$$
m H(x,y)\ge 0.45 D(x)D(y)+c m^2.
$$
Among equal-length comparisons $xy\to zw$ of marked edges, the chosen order passes if all three tests hold.

1. The direct motion occurs at most $H_0$ times in this set of comparisons.
2. Both matches satisfy $m\sum_i d_i(x)d_i(z)\le D(x)D(z)$ and the corresponding inequality for $y,w$.
3. The discrepancy $\sum_i |R_i(x,y)-R_i(z,w)|^2$ is at most $cm$.

**FewFailures** requires that for each $\beta>0$ one can choose the cutoff $H_0$, a sufficiently small Gram tolerance and a population threshold, so at most $\beta |G|^3$ comparisons fail in both orders. The same bounds must work for every allowed family of normalized arrays and every symmetric marked set. The definition handles the second order by reversing the target. The large marked set constructed in the proof is symmetric.

For a population of size $n$ and at most $Cn$ distances, Lean proves $|E|^2\le 3C\beta n^4$ for marked sets with at most $\beta n^3$ double failures, once the Gram masses are small enough. A large residual gives a marked set of positive edge density, contradicting that bound for sufficiently small $\beta$. This gives one sufficient condition. The next step restricts the families on which the comparison bound is needed.

## How the packing proof closes

[ThreeJoined](../priority/ThreeJoined.lean) uses [the unconditional packing theorem](../priority/TurnFinish.lean). The proof does not need the stronger double-failure assertion for arbitrary lists. It suffices to rule out a large separated family. The following choices are internal to the proof.

1. [TensorSelect](../priority/TensorSelect.lean) extracts a subfamily with at least two arrays and simultaneously small centered subsums for $A,B,|A|^2,|B|^2,AB$. All averages use this same subfamily. [SelectedPacking](../priority/SelectedPacking.lean) shows that an estimate on such families suffices because separation passes to a subset.
2. [TensorRegular](../priority/TensorRegular.lean) identifies the match-size error with a centered Gram entry of the intensity. [TensorFluct](../priority/TensorFluct.lean) bounds the mass of these entries. The positive allowance in $D$ pays for each irregular match. Properness bounds the number of possible completions to a comparison.
3. [TensorApprox](../priority/TensorApprox.lean) and [TensorTransfer](../priority/TensorTransfer.lean) control the squared difference between the two interaction tensors on equal-length edges. The normalized length product is constant within a length class. The remaining terms are controlled by the small subsums, the Gram bounds and injectivity within each pinned row. [TensorTail](../priority/TensorTail.lean) reduces the count to comparisons with frequent motions in both orders.
4. [RichDomains](../priority/RichDomains.lean) associates a domain of matched sites to each motion. More than $(N+1)^2$ comparisons give a domain of size at least $N+1$. [TurnAffine](../priority/TurnAffine.lean) provides normalized coefficients for the action in each embedding. Reversing the target pair negates one coefficient. [TurnSigned](../priority/TurnSigned.lean) combines the two identities, bounding the squared tensor by a diagonal term and the errors caused by centering.
5. [TurnCross](../priority/TurnCross.lean) bounds the diagonal contribution using the two Gram masses. [TurnCenter](../priority/TurnCenter.lean) and [TurnSums](../priority/TurnSums.lean) sum the errors with their multiplicities. Fixing the motion and both source sites specifies the comparison. [TurnEstimate](../priority/TurnEstimate.lean) gives a bound on the total squared tensor over the two-order tail of
$$
\left(4(2R)^3\sqrt{\epsilon}
+256(2R)^3\sqrt{48R^2\rho}\right)|I|\,|U|^3,
\qquad
2R^2((2R)^2/N+\epsilon)\le\rho^2.
$$
6. [TurnFinish](../priority/TurnFinish.lean) chooses $\rho=\sqrt{4R^2\epsilon}$ and $N$ large enough that $(2R)^2/N\le\epsilon$. The coefficient tends to zero with $\epsilon$. Every marked source contributes at least $0.005\eta^2|I|$, unchanged by reciprocal stretching. This gives the desired count at any fixed positive tolerance. The selected family argument then proves packing.

The [verification transcript](../priority/packing-result.txt) contains the theorem types, axiom checks and module replays for this part.

## Uniform termination of the local construction

[BranchJoined](../priority/BranchJoined.lean) replaces the full local construction by a single [StepInput](../priority/BranchStep.lean). This still needs to be proved. For any fixed loss budget and any population of size at least $n/20000$, one bounded family of subsets and one small exceptional set must work at every sufficiently large prime. For each retained pin and prime, the chosen subset must separate the pin from outside partners. The subset can be small, satisfy the sparse first-digit criterion, or be a smaller ball with a definite exterior population.

Here is why repeated application stops. The argument works with finite populations. It allows an arbitrary positive loss schedule for the exterior masses, fixed before the population size is chosen.

1. Write $f,g$ for the two multiplicative radii and $T$ for the population at the end of a branch, of size at least $n/20000$. [BranchAnchor](../priority/BranchAnchor.lean) finds $o\in T$ and $b>0$ such that for every $x$ at least $n/J$ sites $y\in T$ satisfy $g(x-y)=\max(b,g(x-o))$. It uses the incidence estimate to put many pairs at a common second radius.
2. At level $i$, at least $n/d_i$ sites $x$ have $f(x-y)=r_i$ for all $y\in T$. The $r_i$ strictly decrease. The product $r_i\max(b,g(x-o))$ occurs on at least $n/J$ distances from $x$. [BranchLabels](../priority/BranchLabels.lean) puts all such products on a common list of size at most $(C+1)J$. Retain the largest class for one product at each level.
3. If a later level repeats the product, its second radius is strictly larger. By [BranchSeparation](../priority/BranchSeparation.lean), a pin there sees a constant product against the entire retained class of the earlier level. Those values are distinct across later repetitions. [BranchRepeat](../priority/BranchRepeat.lean) bounds the number of repetitions by $(C+1)d_i(C+1)J$. [BranchColors](../priority/BranchColors.lean) turns these index-dependent bounds into a finite depth bound. [BranchLimit](../priority/BranchLimit.lean) is uniform in the prime.
4. [BranchBudget](../priority/BranchBudget.lean) sets the loss budget before each step, accounting for all children of previous steps. [BranchTree](../priority/BranchTree.lean) builds the common family by induction. [BranchFinish](../priority/BranchFinish.lean) proves that one simultaneous refinement suffices. The [local transcript](../priority/branch-result.txt) records the proof checks.

## Two simultaneous leading scales

[LeadJoined](../priority/LeadJoined.lean) replaces the general refinement by [BalancedInput](../priority/LeadAssembly.lean). For each relevant prime on the local population, each coordinate now has a radius containing the population. Every pin reaches the full radius against a fixed positive fraction of the population. The proof constructs finitely many such populations simultaneously.

* [LeadBall](../priority/LeadBall.lean) defines the smallest radius of a ball missing at most $1/m$ of the sites. Increase $m$ along any sequence that at least doubles. A strict change at every consecutive pair of indices produces [disjoint shells](../priority/LeadShell.lean) with prescribed lower bounds on their sizes. [LeadClump](../priority/LeadClump.lean) finds a frequent radius in each shell. [LeadRising](../priority/LeadRising.lean) proves the version of the exterior argument for increasing radii. [LeadStable](../priority/LeadStable.lean) concludes that some two consecutive thresholds have the same radius.
* [LeadWindows](../priority/LeadWindows.lean) applies that theorem to a subsequence of indices for one coordinate. The intermediate indices leave enough room to find stability for the reflected coordinate in the same interval. [LeadFit](../priority/LeadFit.lean) intersects the two resulting balls.
* At a fixed index, discard the union of all sites outside the paired balls for any prime using that index. [LeadOutside](../priority/LeadOutside.lean) shows that each discarded site sees many lengths whose product levels are too large to occur inside its two balls. [LeadUnion](../priority/LeadUnion.lean) bounds the union over all primes by counting new lengths contributed by successively uncovered sites. [LeadBalance](../priority/LeadBalance.lean) checks the two spread conditions on the remaining population.
* [LeadFinish](../priority/LeadFinish.lean) uses a geometric loss budget, so the same total loss bound works regardless of the number of indices. [LeadAssembly](../priority/LeadAssembly.lean) applies the balanced refinement on each population. This proves the reduction to the two spread leading digits. See the [leading scales transcript](../priority/leading-result.txt).

## The residue-class estimate

[DigitJoined](../priority/DigitJoined.lean) uses [ClassInput](../priority/DigitStep.lean). A joint class consists of all sites having the same two leading digits as the chosen site, equivalently both gaps have radii strictly below their respective leading radii. Consider primes where both leading digits are spread and the sparse-ball criterion does not already apply. Two uniform bounds are required.

1. At each such prime the number of joint classes is bounded independently of the configuration size.
2. At a fixed relative mass threshold, all the classes at least that large lie in a single bounded family of exact subsets shared by those primes.

The second bound may depend on the threshold. The first may not. The prime characteristic and population thresholds can grow when the mass threshold decreases. The next step proves the second claim given the first and a weaker approximation property.

[DigitDraw](../priority/DigitDraw.lean) chooses successively smaller mass thresholds using the preceding family bound. With at most $B$ classes, some two successive thresholds among $B+1$ intervals give [the same large classes](../priority/DigitInterval.lean). The union missed by the larger classes is therefore small even at the finer threshold. [DigitDiscard](../priority/DigitDiscard.lean) budgets this loss simultaneously over all subfamilies. [DigitChild](../priority/DigitChild.lean) proves that distinct classes separate the two sites in at least one coordinate. Each child has the required exterior population because the first digit is spread. [DigitFinish](../priority/DigitFinish.lean) combines these arguments with the preceding reductions. The [class transcript](../priority/class-result.txt) includes the resulting theorem statement.

## From approximate descriptions to exact classes

[ClassUpgrade](../priority/ClassUpgrade.lean) weakens the second requirement in the preceding section. For any $H,J>0$ it suffices to supply a bounded list of sets $U$ so that each joint class $A$ of size at least $|S|/H$ has some $U$ satisfying
$$
 U\subseteq S,\qquad |U|\ge |S|/(2H),\qquad |U\setminus A|\le |S|/J.
$$
No bound on $|A\setminus U|$ is required. Both the bounded alphabet and this approximation property are still hypotheses of [ClassJoined](../priority/ClassJoined.lean).

1. [ClassPartners](../priority/ClassPartners.lean) finds large classes $B,D$ separated from $A$ in the first and second coordinates respectively. [ClassSeparate](../priority/ClassSeparate.lean) shows that for any $x\in A$ and $y\notin A$ in the population, at least one of $A,B,D$ yields disjoint lists of squared lengths from the two pins. When one coordinate is close, equality of the two products would make a term of full product radius equal to a term of strictly smaller radius.
2. Substitute the three approximate sets. For the distinguishing list, each common length uses an exceptional partner in at least one of the two rows. [ClassTests](../priority/ClassTests.lean) takes the Cartesian product of the three lists. It bounds the product intersection using this one small intersection and the two trivial bounds. The product has large size because all three sets are large and the rows are injective.
3. [ClassPacking](../priority/ClassPacking.lean) bounds the number of different membership patterns by adding nearly disjoint lists. Every class is a union of these patterns. [ClassGroup](../priority/ClassGroup.lean) sums over triples of approximate sets. This gives a single bounded family of exact classes simultaneously over the relevant primes.

## Why a single-prime bound suffices

[FlexData](../priority/FlexData.lean) specifies which properties of the complex arrays the packing proof uses. These include normalization, equality of products on equal lengths and the two linear relations on motion domains. They make sense for maps defined just on the finite population. [FlexResidual](../priority/FlexResidual.lean) proves packing for these maps via the energy, error and transfer estimates. [FlexNear](../priority/FlexNear.lean) chooses representatives of the packing cells. For arrays with separation $μ$, the sites at distance at least $μ/3$ from the representative cost only a small fraction of the population. Each sufficiently large class therefore has a large part inside one representative fiber. Counting fibers of relative size at least $1/(2H)$ takes at most $2H$ choices per representative. [FlexLift](../priority/FlexLift.lean) assembles these approximations across all the primes. See the [array transcript](../priority/flex-result.txt).

For a bounded number of joint digits, the two scalar coordinates together use a bounded number of symbols. [LiftTable](../priority/LiftTable.lean) realizes them in the complex unit disk, preserving equalities of products of differences and keeping distinct symbols a uniform positive distance apart. [LiftTableField](../priority/LiftTableField.lean) and [LiftTableSeq](../priority/LiftTableSeq.lean) argue by contradiction using a product of fields of unbounded characteristic, a prime ideal, and the Nullstellensatz. Inverse variables enforce the required inequalities. [LiftTableUniform](../priority/LiftTableUniform.lean) makes the separation uniform by finiteness of the possible relation tables.

[LiftScale](../priority/LiftScale.lean) and [LiftResidue](../priority/LiftResidue.lean) give integral coordinates and residue reduction. [LiftCode](../priority/LiftCode.lean) transfers the product equalities. [LiftRatio](../priority/LiftRatio.lean) and [LiftAction](../priority/LiftAction.lean) recover the motion relations. [LiftNormalize](../priority/LiftNormalize.lean) centers and rescales the coordinates using spread. [LiftBuild](../priority/LiftBuild.lean) proves that the resulting fibers are exactly the joint digit classes. [LiftFinish](../priority/LiftFinish.lean) gives `regions_of_alphabet` and [LiftJoined](../priority/LiftJoined.lean) applies it. The [transcript](../priority/lift-result.txt) records the hypotheses and replays.

## Proof of the single-prime bound

The following steps prove [AlphabetInput](../priority/LiftBuild.lean) and then [RegionInput](../formal/Erdos657/LocalSitesRegions.lean). They need no extra geometric assumptions. The [first transcript](../priority/alpha-result.txt) and [second transcript](../priority/atom-result.txt) cover the 33 modules in this part.

1. [CodeCross](../priority/CodeCross.lean) and [CodeRules](../priority/CodeRules.lean) derive [the residue laws](../priority/AlphaData.lean) from the scaled coordinates. Equal true lengths give equal products of coordinate differences. Direct and reversing motions give homogeneous relations on differences. Their formulation covers zero differences without division.
2. [RevBound](../priority/RevBound.lean) and [RevMarked](../priority/RevMarked.lean) count the motions whose two matches have the same mark. They use the two real incidence charts and a single deletion before summing over the marks. Reflecting the sources and conjugating the coefficients gives the reversing count. [AlphaDomain](../priority/AlphaDomain.lean) counts off-diagonal pairs of sources of the same joint value. If only two values can occur for each contributing motion, [AlphaCompare](../priority/AlphaCompare.lean) and [AlphaFew](../priority/AlphaFew.lean) bound the number of comparisons when all joint classes are small.
3. A positive proportion of sites on each of [two parallel fibers](../priority/Twin.lean) forces a large joint value by applying the reversing count to marks given by differences of the other coordinate. [AtomMarginal](../priority/AtomMarginal.lean) applies this on a union of separated balls. If all values of the first digit were small, failure of the thinness condition would give two such balls for the other coordinate. [AtomScale](../priority/AtomScale.lean) reads that coordinate at the distance between the centers. This yields a contradiction. Interchanging the two coordinates gives a frequent value of each.
4. [AxisCount](../priority/AxisCount.lean) uses direct motions between the two axes. Translating the two frequent values to the origin, either the origin is frequent or each axis has many sites away from it. [FirstPin](../priority/FirstPin.lean) gives a frequent joint value in both cases.
5. [HyperCount](../priority/HyperCount.lean) proves that a large nonzero product level contains a frequent value. [HyperPairs](../priority/HyperPairs.lean) uses the target order with inverted ratio, so direct motions suffice. [PinCount](../priority/PinCount.lean) bounds the number of different products relative to one frequent value by counting disjoint lists of true lengths. [Pinning](../priority/Pinning.lean) finds two frequent values differing in both coordinates, using either the hyperbola argument or the two axes. The two products then allow [at most two choices](../priority/PinPair.lean) for the joint value. This counts every site.
6. [AtomFinish](../priority/AtomFinish.lean) assembles these bounds, applies the finite lifting argument and obtains the regions. [TwoJoined](../priority/TwoJoined.lean) supplies the local records and proves the shape estimate for every bounded degree.

## A uniform theorem for bounded degree

[BoundedField](../priority/BoundedField.lean) combines `many_shapes` with the arithmetic upper bound. If a proper set of size $n$ in a real number field of degree at most $b$ has at most $Cn$ distances, the lower estimate eventually gives $n^{27}\le |\mathrm{shapes}(P)|^{10}$. The [upper estimate](../formal/Erdos657/Reduction.lean) then gives

$$
 n\le ((24^3+64B)C^8)^{10},
$$

where $B$ is the uniform square bound for degree $b$. Both thresholds are independent of the field. Thus for fixed $b,C$ the ratio must eventually exceed $C$. [The transcript](../priority/span-result.txt) prints the quantifiers. This proof also shows that `PositiveCore` suffices for arbitrary real coordinates. Retaining $1/M(C)$ of the sites increases the ratio bound only to $C M(C)$. Proving that such a retained set exists is the remaining problem.

## From one pin to a common coordinate field

All three special cases below are theorems with uniform size thresholds. As in the original problem, the finite planar set must be proper, including on collinear triples. All distance labels in the Lean files are squared Euclidean distances. Write $n=|P|$.

### Recovering the metric

[AffineAvoid](../priority/AffineAvoid.lean) proves `affine_field`. For fixed $b,C$, the bound $|D(P)|>Cn$ holds for every sufficiently large $P$ which an invertible affine map takes into $K^2$ for some real number field $K$ of degree at most $b$. The affine map and the field may vary. An affine map can change which distances are equal. The proof recovers a similarity before applying the earlier bounded-degree theorem.

1. Under the contrary distance bound, [AffineTriple](../priority/AffineTriple.lean) applies the difference-set estimate to the sites as complex numbers. Properness excludes nonconstant three-term progressions. More than $4(|D(P)|+1)$ displacement vectors force five vectors at one radius. Each direction accounts for at most two of them. Thus some three vectors $u,v,w$ have equal positive lengths and pairwise distinct directions.
2. Under an invertible affine map, determinants of displacement pairs all acquire the same nonzero factor. Hence [ratios of oriented areas](../priority/AffineChart.lean) belong to $K$. Express $w=a u+b v$ by these ratios. Both coefficients are nonzero. The [metric calculation](../priority/AffineMetric.lean) gives
   $$\cos\angle(u,v)=\frac{1-a^2-b^2}{2ab}\in K.$$
3. Translate one site to the origin and rotate and scale to send $u$ to $(1,0)$. The first coordinate of $v$ is the cosine. Its second coordinate has square in $K$, so [one extension of degree at most two](../priority/AffineQuadratic.lean) contains both coordinates. Every other displacement is a linear combination of $u,v$ over $K$. The [transport proof](../priority/AffineBound.lean) preserves properness, cardinality and the bound on the distance count. Now apply [bounded_field](../priority/BoundedField.lean) with degree bound $2b$.

### Many pairs in a scaled field

[AffineDense](../priority/AffineDense.lean) proves `dense_field`. Fix $b,C,M$ with $M>0$. Suppose $r\ne0$ and $K$ has degree at most $b$. If at least $n^2/M$ ordered pairs $(x,p)$ satisfy $r\|x-p\|^2\in K$, then $|D(P)|>Cn$ for all sufficiently large $n$. The count includes diagonal pairs. There is no requirement that $r$ belong to $K$.

[First select](../priority/AffinePopular.lean) at least $n/(2M)$ sites, each with at least $n/(2M)$ eligible pins. For every nonempty subset of those sites at least $n/(4M)$ pins see at least $1/(4M)$ of the subset. Choose one such pin, restrict to its neighbors, then repeat twice. In a putative counterexample, no fixed positive fraction of the sites can be collinear. Indeed all the area-ratio conditions would hold vacuously on that line, contradicting [area_divergence](../priority/AffineBound.lean). This lets the second pin differ from the first and the third avoid their line.

The three pins now share at least $n/(2M(4M)^3)$ neighbors. Subtracting the measurements for two pins and then for two neighbors gives a linear projection of the displacement of those neighbors. The three noncollinear pins give [two independent projections](../priority/AffineChart.lean) in $K$. This contradicts the affine result on the common neighbors, with the distance constant adjusted for the retained fraction.

### A single pin with repeated labels

[AffinePin](../priority/AffinePin.lean) proves `pin_field`. Suppose one point sees at least $n/A$ sites with scaled squared distances in the same $K$. Require each of these distances to occur on at least $n/B$ ordered pairs. Properness makes the chosen labels distinct. Their disjoint families therefore contribute at least $n^2/(AB)$ pairs to the preceding theorem.

[AffineJoined](../priority/AffineJoined.lean) uses this with the preselected set of sites having many rich neighbors. Its `PinInput` requires finding one such point and one scaled field on a fixed positive fraction of its rich neighbors. This existence assertion is unproved. The implication to the unrestricted limit is conditional. The [audit](../priority/affine-result.txt) prints the hypothesis and the three special cases.

## Open geometric estimates

* [GraphExclusion](../formal/Erdos657/Charts.lean) requires a uniform lower bound on the largest squared deviation from each complex affine graph on a large bounded set with both coordinates spread. The [chart selection](../formal/Erdos657/ChartsSelection.lean), [moment](../formal/Erdos657/ChartsMoments.lean) and [normalization](../formal/Erdos657/ChartsPins.lean) arguments are checked. Excluding exact lines alone would not provide the needed uniform bound.
* [StressGap](../formal/Erdos657/VelocityStress.lean) asks for a uniform scalar estimate on the squared-length labels tested against affine dependencies of at most four sites. [VelocityEnergy](../formal/Erdos657/VelocityEnergy.lean) proves the coercive inequality used to convert that estimate into velocity rigidity. [VelocityAffine](../formal/Erdos657/VelocityAffine.lean) excludes exact affine shears on sufficiently large pieces. Its counting argument allows at most four first-coordinate displacements per distance. A neighborhood of four values can contain arbitrarily many values, so this leaves the approximate case open.


## Restricting both remaining tests

[SpanJoined](../priority/SpanJoined.lean) proves the same limit under [RestrictedExclusion](../priority/TubeReduce.lean) and [SpanRigidity](../priority/SpecFinish.lean). The [first transcript](../priority/motion-result.txt) and [second transcript](../priority/span-result.txt) cover these reductions.

### The graph test

Consider a bounded part of an embedding with both coordinates spread. [TubeWidth](../priority/TubeWidth.lean) bounds the slope of a sufficiently good affine approximation away from zero. [TubeLine](../priority/TubeLine.lean) then shows that the first-coordinate displacements on two edges with equal true lengths have approximately equal squares. One target order gives approximately equal shifts on the two matches by [TubePairs](../priority/TubePairs.lean). Fix any sparseness parameter and motion threshold. For arbitrarily small $r>0$, under the corresponding tube width, one of the following must occur.

1. Two disks of radius $10r$ have centers separated by a constant depending only on the box and spread bound. Each contains a fixed fraction of the sites, independent of $r$. [Islands](../priority/Islands.lean) obtains the second disk from the first by finding a true length occurring from many separated pins. There are two choices of sign for its approximate displacement.
2. All disks of radius $4r$ centered at sample values have small mass. [TubeCells](../priority/TubeCells.lean) and [TubeMark](../priority/TubeMark.lean) use four shifted grids to turn approximate equality of shifts into exact equality of marks. [TubeCount](../priority/TubeCount.lean) proves that many comparisons have high multiplicity in both orientations. For any partition with at most the prescribed number of cells, [TubeSupport](../priority/TubeSupport.lean) retains a positive fraction with controlled concentration in both domains. The partition can depend on the sample. The retained comparisons can depend on the partition.

[GridEnergy](../priority/GridEnergy.lean) measures the concentration of a domain by summing squared cell populations divided by the corresponding population fractions. [GridBudget](../priority/GridBudget.lean) bounds this energy over motion families, using properness to control each ordered pair of distinct sources. [GridMotion](../priority/GridMotion.lean) and [GridSupport](../priority/GridSupport.lean) give the estimates for both orientations. [TubeCase](../priority/TubeCase.lean) applies the alternative to the framed sites. The [diffuse argument](#the-diffuse-graph-case) below uses three successive applications of the second alternative.

### The velocity test

[SpecTrace](../priority/SpecTrace.lean) uses the orthogonal projection inequality on the contributions of each length class. [SpecChart](../priority/SpecChart.lean) bounds the size of an orthonormal family of centered velocities orthogonal to the diagonal changes, with comparison errors at most $\sqrt{\kappa}$. The bound used in [SpecFinish](../priority/SpecFinish.lean) is

$$
  m\le \left\lceil 32(2C+1)R^2/\kappa\right\rceil.
$$

[SpecGreedy](../priority/SpecGreedy.lean) constructs a single such family per chart, selecting directions in successive orthogonal complements. For any unit velocity with defect at most $\tau$, [SpecGap](../priority/SpecGap.lean) gives an element of this span whose mean squared error is at most

$$
  \left(2^m(\tau+1/|U|)/\sqrt{\kappa}\right)^2.
$$

The span can vary with the sample. A uniform positive lower bound for the defect on unit vectors in these spans is still needed. The dimension bound alone allows a single direction with defect tending to zero.

## Further estimates for graph exclusion and rigidity

[GridSeparated](../priority/GridSeparated.lean) proves a count with both edges separated. Assume that each site has at least $n/M$ horizontal differences of size at least $d>0$, as in `Apart`. Keep those ordered edges before counting equal-length pairs. Reversal preserves this selection. The lower bound on aligned comparisons loses a factor of $M^2$ from the two edge choices. Under the stated sparseness and approximate-square conditions, for every partition into at most $H$ cells at least $n^3/(32M^2C)$ comparisons survive with both edges separated and both motion domains regular for the partition. Here $C,M,H$ are fixed positive integers and the sparseness and size cutoffs depend on them. This supplies separated edges for the [direct-motion estimate](../priority/GridAnchor.lean).

[GridRankCapture](../priority/GridRankCapture.lean) extracts a positive fraction of sites covered by one chosen neighborhood per horizontal cell. Its hypotheses include a family of local partitions, a comparison count and a bound on exceptional comparisons. [GridTube](../priority/GridTube.lean) and [GridAnchor](../priority/GridAnchor.lean) prove geometric estimates for reversing and direct motions. The [next stage](#the-diffuse-graph-case) constructs the partitions and completes the diffuse argument.

For two separated populations of radii $a,b$ in both split coordinates, [IsleZoom](../priority/IsleZoom.lean) gives two alternatives. Large subpopulations can have all cross products of coordinate differences within $76ab$ of each other. Otherwise there are many internal comparisons with controlled relative error in both displacements. [IsleProjection](../priority/IsleProjection.lean) obtains the latter under a sparseness assumption on the first-order projection. The [rescaled analysis](#the-remaining-concentration-case) treats dispersed horizontal projections.

[FluxTest](../priority/FluxTest.lean) gives another way to prove velocity rigidity. Start with the coefficient vector of a distance class of size $m$. [Local progress](../priority/FluxLocal.lean) asks for an allowed update at each reachable vector that either brings its squared norm below or equal to $\kappa m/(4(2C+1))$ or decreases it by at least $\varepsilon m/|U|$. The update uses an equal-length comparison and can correct for similarity directions. Uniform progress would give [decay](../priority/FluxUniform.lean) and then the required rigidity estimate. The uniform progress bound remains open.

## The diffuse graph case

[BandDiffuse](../priority/BandDiffuse.lean) proves a finite exclusion with three successive tests. Write $X,Y$ for the two embedded coordinates. A test at radius $r$ with parameter $J$ asks that each disk of radius $4r$ centered at a site contain at most $n/J$ sites when projected to $X$. Fix a linear bound $Cn$ for the number of squared distances and a bound $B$ for $|X|$.

1. The first test uses a mass bound depending only on $C$. Choose a radius $d>0$ at which it holds.
2. The second mass bound can depend on $C,B,d$. Choose $h>0$ with $4h\le d$ at which it holds.
3. The last mass bound can also depend on $h$. Choose $r>0$ with $4r\le d$ at which this last test holds.

For all sufficiently large proper samples passing the tests, some site has $|Y-X|>\delta$ for a uniform $\delta>0$. The constants can deteriorate as the chosen radii decrease. In particular, the theorem allows arbitrarily slow decay of ball masses. A single dispersion test at an unspecified fine scale would give different quantifiers.

### Why a positive patch suffices

* [GridJoinedAnchor](../priority/GridJoinedAnchor.lean) controls every match of a direct motion using a single separated comparison. [GridJoinedEligible](../priority/GridJoinedEligible.lean) preserves many comparisons when requiring the target radius to be at least the source radius. Reversing the two edges in the count is important here.
* [AdaptiveData](../priority/AdaptiveData.lean) chooses cell radii by local population. [GridJoinedNet](../priority/GridJoinedNet.lean) iterates this construction through disjoint ranges of populations. [GridJoinedWidth](../priority/GridJoinedWidth.lean) gives a fixed positive fraction on which the variation of $Y-X$ within each cell is small relative to its total variation. The density loss is independent of the requested precision. [GridJoinedUniform](../priority/GridJoinedUniform.lean) also gives a version that uses horizontal distance alone.
* [AdaptiveOptions](../priority/AdaptiveOptions.lean) selects finitely many representatives for reversing motions with nearly equal horizontal shifts. [AdaptivePatch](../priority/AdaptivePatch.lean) subtracts their affine height formulas from those of direct motions. [AdaptiveGain](../priority/AdaptiveGain.lean) and [AdaptiveTube](../priority/AdaptiveTube.lean) obtain an arbitrarily large improvement in tube width on a fixed fraction of the sites.
* [TubeExact](../priority/TubeExact.lean) excludes exact lines on any fixed positive fraction of a large sample. [AdaptiveMinimal](../priority/AdaptiveMinimal.lean) uses near-minimal width for covering half the points. [AdaptiveMajority](../priority/AdaptiveMajority.lean) produces a line carrying a fixed fraction at width $\eta w$ and fewer than half at width $w/10$, with $w>0$.
* [TubeRecenter](../priority/TubeRecenter.lean) places that new line on the diagonal. [BandExtract](../priority/BandExtract.lean) selects two separated groups, one in the narrow strip and one outside the wider strip with residuals in one quadrant. [BandSeparate](../priority/BandSeparate.lean) finds a reversing motion with two separated matches inside the strip and a match on the other group. The inside matches control the affine term. The outside match would have to reverse the sign of the residual. [BandIncompatible](../priority/BandIncompatible.lean) and [BandExpand](../priority/BandExpand.lean) make this impossible for sufficiently small $\eta$. The quadrant argument handles all outside magnitudes at once. A separate [height-band estimate](../priority/BandUniform.lean) controls comparable residual magnitudes directly.

### The remaining concentration case

[BandIslands](../priority/BandIslands.lean) converts any failed dispersion test to two separated disks, each with a fixed fraction of the sites. The hypothesis `IslandGap` asks to rule out that pair of disks in a sufficiently narrow normalized tube. [BandGraph](../priority/BandGraph.lean) proves that this one hypothesis suffices for graph exclusion in the original charts.

[BandConcentration](../priority/BandConcentration.lean) gives a further restriction. On one of the disks, a sequence of four horizontal dispersion tests leads to a contradiction when the disks are small enough relative to their separation. [ZoomIslands](../priority/ZoomIslands.lean) first produces an affine piece. [ZoomTransfer](../priority/ZoomTransfer.lean) rescales it and preserves the three tests needed for the diffuse theorem. The remaining difficulty is repeated concentration at successively smaller radii. [ZoomTreeTail](../priority/ZoomTreeTail.lean) supplies an estimate for ordered partitions under additional hypotheses on the order and ranks. Constructing partitions with those properties from the geometry is open.

## What remains in velocity rigidity

[DriveSparse](../priority/DriveSparse.lean) proves decay for a distance class of at most $\theta|U|$ ordered pairs, for a small uniform $\theta$. The update budget is $|U|$. [DriveBridge](../priority/DriveBridge.lean) combines this with a hypothetical estimate for the larger classes. [DriveStable](../priority/DriveStable.lean) selects a bounded number of pairs that test approximate motions simultaneously, even when a small set of sites is forbidden.

[DriveNextVelocity](../priority/DriveNextVelocity.lean) proves a field restriction on each sufficiently large normalized regular row. A bounded number of actual embedded squared distances generates a field over which the entire embedded split field lies in a finite extension. Both the split and real coordinate fields have bounded transcendence degree over $\mathbb Q$. The extension degree can depend on the sample. This result does not provide the uniform number-field degree bound needed by the shape estimate.

[DriveSampled](../priority/DriveSampled.lean) restricts the remaining decay test to such rows. The missing estimate is a uniform bound on the updates for the larger distance classes that achieves the total energy threshold in [FluxDecay](../priority/FluxDecay.lean). The [combined theorem](../priority/GeometryJoined.lean) lists both this test and the concentration hypothesis as arguments.

## Scope of the check

The five-input theorem imports the restricted finite estimates used by the original joined theorem. It checks that neither the earlier planar conclusion nor the consequences obtained from that conclusion are present in the environment. The [verification guide](lean-status.md) identifies the external inputs. The two-input version uses the extra rich-motion estimate, the finite packing proof and both orientations of the incidence bound. The limit remains conditional.

## Separated disks and two pins

[RefinementJoined](../priority/RefinementJoined.lean) gives two additional sufficient conditions for the full limit. Each uses [IslandGap](../priority/BandIslands.lean). One pairs it with [RatioBound](../priority/VFlowRatio.lean), the other with the weaker [PinBound](../priority/VFlowPins.lean). Neither condition on ratios has been established for every possible counterexample. The [earlier route](../priority/GeometryJoined.lean) through velocity rigidity remains available.

### What concentration gives

[ShellPair](../priority/ShellPair.lean) works at an arbitrary center in the sample. A subset of fixed positive density omitting that center contains another subset of uniformly positive density on which each of the two embedded distances to the center varies by a factor of at most three. The two annuli can have different radii. Their intersection still captures the same selected points.

[ShellJoint](../priority/ShellJoint.lean) concerns two separated disks in both coordinates. Given any positive function $f$ of a natural number, choose a uniform bound $N$, a size threshold and a separation requirement. In every qualifying sample some $J\le N$ and some center in the first disk give a smaller disk of radius $f(J)$ times the first radius containing at least $n/J$ of its points. Here $n$ counts the whole sample.

The order of choices matters. [ShellChunk](../priority/ShellChunk.lean) converts the successive horizontal sparsity tests into a choice among four bounds. [Reflection](../priority/ShellWindow.lean) brings the second coordinate under the same estimate. The first pass uses a radius small enough for every allowed outcome of the second pass. This argument supplies no single density valid at arbitrarily small radii.

### Counting across cuts

[IslandForceFamily](../priority/IslandForceFamily.lean) gives a lower bound for rich comparisons from a family of edge sets with short descriptions and controlled overlap. [GeoTreeMotion](../priority/GeoTreeMotion.lean) bounds a sum of squared matching counts for motions satisfying the separation and projection hypotheses of a nested partition. [GeoTreeDirections](../priority/GeoTreeDirections.lean) constructs a real projection for finitely many distinct complex values. The step from the concentrated samples to partitions satisfying all of these hypotheses is still open.

### Why two pins suffice

[Length generation](../priority/VFlowFinish.lean) assumes packing and regular charts. Under the size, richness and distance-count conditions in the theorem, a bounded number of actual normalized squared distances generate a field containing every normalized squared distance of the selected core. The split coordinate field has degree at most two **over that generated field**. The latter field can still have unbounded degree over the rationals.

For [PinBound](../priority/VFlowPins.lean), take two distinct core points $o,e$ and divide each squared distance to either of them by the squared distance between them. Each resulting number must satisfy a nonzero rational polynomial of bounded degree. The polynomial may vary with the number. In the frame where the pins are at zero and one, two such measurements determine a point up to reflection. A bounded number of possible images for each measurement therefore gives a bounded number of images for each squared distance. [VFlowScalar](../priority/VFlowScalar.lean) uses the bounded sample to obtain a uniform bound for the degree of the whole split field over the rationals. The outstanding question is how to obtain suitable pins.

The [transcript](../priority/refinement-result.txt) prints the assumptions and theorem types, followed by the axiom reports and the kernel replay in dependency order.

## Partitions and individual degrees

### A quantitative partition

Fix the linear distance bound and the density of each of two separated disks in the product chart. Choose a separation factor $B \ge 3$, a population parameter $H>0$ and a loss parameter $D>0$. [ShellPartition](../priority/ShellPartition.lean) provides a uniform count $N$, a size threshold and a relative smallness threshold for the two original disks. In the first disk $U$ the conclusion is as follows.

* A retained set $S$ loses at most $2|U|/D$ points.
* At most $N$ disjoint cells cover $S$. Each is cut out by a disk centered in $U$, of some radius $r>0$, using the maximum of the two coordinate distances. Even before the deletions, that disk holds at most $|U|/H$ points of $U$.
* Every retained point outside this cell has distance greater than $Br$ from its center.

[ShellGuard](../priority/ShellGuard.lean) finds at most $H$ centers that detect every excessively populated disk. [ShellMany](../priority/ShellMany.lean) chooses annuli simultaneously about these centers. [ShellThin](../priority/ShellThin.lean) applies the earlier joint concentration theorem to obtain a smaller disk far from every guard. [ShellBudget](../priority/ShellBudget.lean) charges the loss in a surrounding ring to the previously uncovered population inside the disk. [ShellCover](../priority/ShellCover.lean) sums these charges. [ShellDisjoint](../priority/ShellDisjoint.lean) then keeps disjoint cells without losing any further retained points.

The count $N$ can depend on $B$. A conclusion prescribing $B$ as a function of the output count would require a further argument.

### Matching lengths directly

For fixed disjoint source and target sets, [IslandForceRankLength](../priority/IslandForceRankLength.lean) uses each squared distance to define a partial matching. Properness makes the matching injective, and each ordered pair belongs to exactly one matching. [IslandForceRank](../priority/IslandForceRank.lean) bounds the depth of synchronized ordered cuts with small ties. [GeoTreeDisplay](../priority/GeoTreeDisplay.lean) derives a depth bound for embedded samples under explicit projection and partition hypotheses. [GeoTreeChoice](../priority/GeoTreeChoice.lean) gives a weighted choice of directions. Passing from the disk partition to sufficiently many visible cuts is open.

### Arithmetic conditions that suffice

[PartitionJoined](../priority/PartitionJoined.lean) keeps [IslandGap](../priority/BandIslands.lean) as a hypothesis. Alongside it, either of the following inputs would suffice for the unrestricted limit.

* [DenseDegree](../priority/VFlowDense.lean) requires one positive common scale under which a fixed positive fraction of ordered pairs have nonzero scaled squared distances of individually bounded algebraic degree over the rationals.
* [PivotBound](../priority/VFlowPivot.lean) asks for one point with a positive fraction of neighbors of this kind, using one common scale. Each of those distances must occur on a positive linear number of ordered pairs in the full sample.

The bounds may depend on the linear distance constant. The rational polynomial can differ for every distance. Neither input requires a common number field of bounded degree. Both are still hypotheses. The reduction finds [two points with many common neighbors](../priority/VFlowCommon.lean), controls their mutual distance using [repeated lengths](../priority/VFlowRepeat.lean), and applies the [degree argument](../priority/VFlowLimit.lean) to a large subset. The [audit](../priority/partition-result.txt) records the exact conditions and checks.

## Nested partitions and projection tests

[HierarchyJoined](../priority/HierarchyJoined.lean) proves the minimum limit under [NestedGap](../priority/ShellNested.lean) together with [ProjectionRich](../priority/VFlowExactShadow.lean) or [PredictablePair](../priority/VFlowExactCriterion.lean). None of those three named conditions is established here. The two implications concern the same minimum as the [original geometric route](../priority/GeometryJoined.lean).

### Choosing a separation factor after counting the disks

In [ShellCoupled](../priority/ShellCoupled.lean), the separation factor can be **any prescribed function** of the common upper bound on the two disk counts, with values at least three. The finite partition proof has four main steps.

1. [ShellLocal](../priority/ShellLocal.lean) measures the radius at a point relative to its distance from the nearest guard. Every subset of fixed positive density has a smaller dense subset at one of a bounded list of resolutions.
2. [ShellDiagonal](../priority/ShellDiagonal.lean) extracts a convergent subsequence of the normalized average neighbor counts at all scales. [ShellEnergy](../priority/ShellEnergy.lean) bounds the decrease that would be forced by widespread loss of neighbors. [ShellTypical](../priority/ShellTypical.lean) uses the two estimates to select a common resolution for almost all points.
3. [GuardMerge](../priority/GuardMerge.lean) chooses an empty annulus at each representative, then merges the neighborhoods into disjoint cells. The starting resolution depends on the proposed count bound.
4. [ShellLayers](../priority/ShellLayers.lean) iterates this argument for any fixed depth. The cap on child populations at a given level can use the product of earlier count bounds. The separation factor can depend on the product of all the counts with one added to each.

[NestedCuts](../priority/NestedCuts.lean) records all earlier cell choices in each address. After pruning, at least half of each initial population remains under the loss budget used in [ShellNested](../priority/ShellNested.lean). Each surviving child has at most a prescribed fraction of its parent. The [rank estimate for ties](../priority/NestedCutsPlan.lean) follows whenever the chosen scalar distinguishes siblings.

### What remains in the two-disk argument

A spatial gap between cells can shrink under projection. [IslandForceBinLoss](../priority/IslandForceBinLoss.lean) permits exceptions to sibling visibility and charges a child of size $s$ in a parent of size $t$ the quantity $s\log(t/s)$. For depth $L$, source $U$, target $V$, $n$ ambient points and at most $Cn$ squared distances, the bound under its hypotheses is

$$
L|U||V|\le 8192 C n^2 + 77824 |U| H_{\mathrm{hidden}}.
$$

[IslandForceBinDetect](../priority/IslandForceBinDetect.lean) selects a single pin and scalar direction for a weighted family of tests. Testing every sibling pair can charge the same cell many times. A sufficiently small bound on the total cost for the nested partitions is missing.

### What remains in the field argument

One possible sufficient input concerns real projections. For a pivot $a$ and a second point $y$, the difference $d(x,y)-d(x,a)$ of squared distances is an affine function of $x$. [VFlowExactShadow](../priority/VFlowExactShadow.lean) allows an independent nonzero scale and offset for every $y$. It suffices to obtain values of uniformly bounded individual algebraic degree on a fixed positive fraction of ordered pairs.

Another input concerns exact agreement between two field embeddings. [VFlowExactRecover](../priority/VFlowExactRecover.lean) recovers proportional squared distances from an exact affine prediction on enough pairs, allowing an additional correction depending on the other endpoint. [VFlowExactCriterion](../priority/VFlowExactCriterion.lean) gives the conditional theorem. Control of approximate agreement alone does not establish the needed identities.

The [audit and replay](../priority/hierarchy-result.txt) record the hypotheses separately from Lean's axiom reports.

## Graph exclusion under a projection bound

The new finite theorem [no_graph_clear](../priority/LayoutGraph.lean) proves a case of graph exclusion without a new geometric hypothesis about partitions. For fixed parameters, assume a large proper sample of $n$ points with at most $Cn$ distinct squared distances. Write $X,Y$ for its two independently scaled and translated complex coordinates in a common embedding. Suppose $|X|\le B$ and each point sees at least $n/M$ points at horizontal distance at least $e>0$.

If for some fixed $F\ge 1$ all pairs satisfy

$$
|X(y)-X(x)|+|Y(y)-Y(x)| \le F |(X+Y)(y)-(X+Y)(x)|,
$$

then at least one point has $|Y-X|>\tau$ for a uniform $\tau>0$. The constants can depend on $C,M,e,B,F$. The positive lower bound applies for all sufficiently large samples.

### Why projection suffices in this case

* [LayoutVisible](../priority/LayoutVisible.lean) converts the sum bound on two separated disks into a bound for the linear functional determined by their chord. It only needs the sum bound within each disk.
* [LayoutCombine](../priority/LayoutCombine.lean) tags the two trees separately. [LayoutRounding](../priority/LayoutRounding.lean) proves that rounding to the last centers preserves the separation needed at every earlier cut.
* [LayoutChoose](../priority/LayoutChoose.lean) selects cut radii away from every pairwise distance among the finitely many projected representatives. [LayoutCount](../priority/LayoutCount.lean) controls the sizes of terminal cells.
* [LayoutObstruction](../priority/LayoutObstruction.lean) applies the direct matching depth bound. [LayoutExclusion](../priority/LayoutExclusion.lean) chooses all the constants before the sample. This works because the required separation may depend on the output count in [ShellLayers](../priority/ShellLayers.lean).

### A necessary pattern of cancellation

The [stronger conclusion](../priority/LayoutPressure.lean) specifies what a counterexample would have to contain. Fix a positive integer $m$, a real $F\ge 1$ and a positive integer $D$. For sufficiently large samples satisfying the horizontal spread and size bounds above, if $|Y-X|\le\tau$ everywhere for a sufficiently small uniform $\tau$, there is a set $U$ of at least $n/N$ points for a fixed $N$. Every subset $S$ of $U$ with at least $|U|/D$ points contains $m$ points such that every distinct pair among them satisfies

$$
F |(X+Y)(y)-(X+Y)(x)| < |X(y)-X(x)|.
$$

[LayoutTangent](../priority/LayoutTangent.lean) proves the underlying finite choice by coloring according to the lengths of ordered chains. [LayoutPersistent](../priority/LayoutPersistent.lean) applies the visible case to subsets of the two disks. [LayoutSparse](../priority/LayoutSparse.lean) and the diffuse exclusion handle samples for which no two disks were specified in advance.

### Remaining scope

[LayoutRemaining](../priority/LayoutRemaining.lean) reduces the two-disk question to a nested configuration with this persistent cancellation on one side. It permits choosing $m,D,F$ after the bound on the number of cells. We still have to rule out that case. The [combined result](../priority/VisibilityJoined.lean) also needs a field input, either the real projection condition or the exact prediction condition discussed above. The [audit and replay](../priority/visibility-result.txt) print these conditions and the resulting implications.
