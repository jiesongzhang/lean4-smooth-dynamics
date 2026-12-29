# Pesin fast leaves and Theorems A and C for invariant graphs

[中文说明](README.zh.md) · [Axiom audit](test/Axioms.lean) · [Proof replay](tools/replay.py)

This optional Lean 4.36.0 project studies fast unstable manifolds at an
intermediate Lyapunov gap. The total space may have **positive** exponents
below the cut. The default `SmoothDynamics` build is unchanged.

## Theorem C and the example in §6

[theoremC](PesinBridge/TheoremC.lean) selects a rate $\gamma$ that is zero or a positive vertical exponent. At positive entropy loss the intrinsic oscillation has lower and upper logarithmic exponents in $[\gamma/A,\gamma/a]$, where $A$ is the largest base exponent. The lower box dimension is at least $k+1-\gamma/a$. See the [proof notes in Chinese](TheoremC.zh.md) for positivity and the pointwise rigidity criterion.

[two_graphs](PesinBridge/ExampleGraphs.lean) constructs two projective skew products over the same cat map. Their vertical spectra in the affine chart agree, yet their oscillation exponents differ at every center. The proof uses uniform two-sided power bounds. It treats the first cosine mode and computes derivatives in the affine chart. The [joint extension](../ly-graphs/Examples.zh.md) treats general expanding integral data and Fourier modes, including the global smooth structure. It also computes the [Haar graph entropy and exact dimension](../ly-graphs/CatEntropy.zh.md) for this cat map.

## A dimension criterion for C¹ lifts

[no_gain_leaf_Lipschitz_C1](PesinBridge/DRegularity.lean) proves pointwise Lipschitz bounds on typical fast leaves when the graph measure has no dimension gain and vertical growth is below the cut. It uses smooth Pesin theory only on the base. [theoremD_of_slope_comparisons](PesinBridge/DCenter.lean) derives the three endpoint conclusions for center graphs from a typical patch, projective fiber charts and strong-arc comparisons. The [joint extension](../ly-graphs/CenterGraphs.zh.md) constructs these data for perturbations of a toral automorphism times the identity and handles both signs of the center exponent. See the [proof and hypotheses in Chinese](TheoremD.zh.md).

## Theorem A

[InvariantGraphs.theoremA](PesinBridge/TheoremA.lean) treats a smooth
submersion $\pi:N\to M$ with positive-dimensional fibers, compact connected
smooth Riemannian manifolds without boundary and $C^{1+\alpha}$ and
$C^{1+\beta}$ diffeomorphisms $f,F$ with $\pi F=f\pi$.
Let $\Phi$ be a continuous equivariant section, $\mu$ an ergodic invariant
base probability absolutely continuous with respect to $\mathcal H^k$,
$k=\dim M$, and $\nu=\Phi_*\mu$. Suppose a positive base Lyapunov exponent
$a$ exceeds every vertical exponent along the graph.

The theorem identifies the maximum vertical exponent $b$ and two intrinsic
fast entropies at a common cut immediately below $a$. Their difference
$\Delta=h_{\rm base}-h_{\rm graph}$ is nonnegative. Zero loss is equivalent
to saturation of almost every entire fast leaf, with inverse leaf maps of
class $C^{1+\min(\alpha,\beta)}_{\rm loc}$. Positive loss implies almost
sure nonsaturation, $0<b<a$ and

$$
\dim_H\Phi(M)\ge\underline{\dim}_H\nu\ge
k+(1/b-1/a)\Delta>k,\qquad
\underline{\dim}_B\Phi(M)\ge k+1-b/a.
$$

### Proof of the dimension bounds

The proof only uses the selected fast foliation. See the
[proof notes in Chinese](TheoremA.zh.md) for the intermediate estimates.

1. [WindowCut](PesinBridge/WindowCut.lean) raises the auxiliary cut
   inside the same gap without changing the two entropies.
   [WindowSmooth](PesinBridge/WindowSmooth.lean) bounds finite-time
   vertical growth from the actual Lyapunov rates. A long iterate handles
   the distinction between the top exponent and the single-step norm.
2. [WindowTracking](PesinBridge/WindowTracking.lean) approximates the loss
   by a finite conditional log-likelihood ratio. If the current base
   atom and an earlier graph observation are known, this ratio admits a
   normalized upper bound on each atom.
   [WindowTower](PesinBridge/WindowTower.lean) integrates the product of
   these bounds by backward induction.
3. At radius $e^{-cn}$ a base cylinder of length $\lceil cn/s\rceil$
   already fits inside a comparable base ball, where $\max(0,b)<c<s<a$.
   [WindowDimension](PesinBridge/WindowDimension.lean) uses the remaining
   iterates to gain every exponent below $(1/c-1/s)\Delta$.
   [WindowLimit](PesinBridge/WindowLimit.lean) rules out $b\le 0$ using
   finite ambient dimension and removes the slack.
4. [WindowSeparation](PesinBridge/WindowSeparation.lean) uses positive
   loss to find separated lifts. [WindowExcursion](PesinBridge/WindowExcursion.lean)
   uses returns and short paths to produce oscillation at all small radii.
   [WindowPacking](PesinBridge/WindowPacking.lean) converts this to the
   lower box bound. [WindowGain](PesinBridge/WindowGain.lean) combines both estimates.

The independent lemmas in [WeakFlag](PesinBridge/WeakFlag.lean) and
[GraphBall](PesinBridge/GraphBall.lean) give a finite-flag inequality and
a dimension comparison by conditional ball masses. Neither is needed as
an assumption in the main theorem.

## Main statements

- [Uniform.lean](PesinBridge/Uniform.lean), `InvariantGraphs.fastLeaf_gap_uniform`.
  Let $a$ be the first exponent above $\sigma$ for an ergodic probability and
  a $C^{1+\beta}$ diffeomorphism of a compact connected boundaryless smooth
  Riemannian manifold. On a common conull set a single injective immersion
  parametrizes the entire fast set for every $\max(0,\sigma)<t<a$. At the
  chosen reference cut the tangent image is characterized by strict exponential
  decay of the backward derivative.
- [Submersion.lean](PesinBridge/Submersion.lean),
  `InvariantGraphs.fast_projection_of_submersion`. Suppose a smooth factor map
  has surjective differential and positive-dimensional fibers. Given an
  equivariant measurable section and a positive base exponent $a$ above all
  vertical exponents along the graph measure, the two fast leaves have the same
  dimension. Projection is locally invertible at the center in leaf coordinates.
  Its derivative and the inverse derivative are locally Hölder.
- [Entire.lean](PesinBridge/Entire.lean), `InvariantGraphs.bijective_fast_projection`.
  On almost every pair of marked leaves, projection is a bijection on their
  **entire** ranges. Only the center needs to be recurrent. This statement
  leaves open whether the given section agrees with that inverse.
- [Saturation.lean](PesinBridge/Saturation.lean),
  `InvariantGraphs.graph_germ_criterion`. For a continuous invariant section,
  almost surely a neighborhood of the lifted center lies in the graph iff the
  section maps the entire base leaf onto the lifted leaf. In that case the
  section agrees with the inverse in local leaf coordinates at the center.

The projection results use finite-dimensional Euclidean model spaces,
everywhere equivariance and an ergodic invariant base probability. Proofs
combine a shifted linear cocycle with the original nonlinear dynamics.
Closed backward tubes isolate the chosen local branch. Compactness makes
the good-center conditions Borel, and recurrence for rational radii upgrades
the local inverse to a bijection on entire leaves.

### Projection away from the center

[RecurrentProjection.lean](PesinBridge/RecurrentProjection.lean) upgrades
the projection to a diffeomorphism on the entire leaf. The argument
works at a common spectral cut with the center projection, the bijection
of ranges and a measurable equivariant section. It uses no volume hypothesis.

1. [CenterLower.lean](PesinBridge/CenterLower.lean) gives a two-point
   lower Lipschitz bound for projection on a small backward tube.
   [TubeLower.lean](PesinBridge/TubeLower.lean) makes this condition
   measurable. Recurrence of the center transports it to each point
   of the leaf. The constant may depend on the point and the radius.
2. [LeafLift.lean](PesinBridge/LeafLift.lean) uses the tube topology to
   obtain a continuous map in global leaf parameters. Local inversion
   after a linear projection gives a Hölder differential.
3. [LeafDiffeomorphism.lean](PesinBridge/LeafDiffeomorphism.lean) transfers
   the metric bound to the derivative. Equal dimensions give invertibility.
   The inverse has the same local Hölder exponent.

## Entropy and saturation in Theorem A

[TheoremAFormula.lean](PesinBridge/TheoremAFormula.lean) proves
`InvariantGraphs.theoremA_formula`. Under the submersion and spectral
hypotheses above, take a **continuous** equivariant section $\phi$ and an
ergodic base probability $\mu\ll\mathcal H^k$, where $k=\dim M$.
The proof constructs the transverse volume estimates and the tangential
Jacobian. Absolute continuity is required only on the base.

The theorem chooses a common cut $0<\tau<a$ above all vertical exponents
almost everywhere. Write $\nu=\phi_*\mu$. For the increasing subordinate
generators $\xi,\zeta$ on the base and total space, the two fast entropies
are finite and their difference
$\Delta=h_\mu(f,W_f)-h_\nu(F,W_F)$ is nonnegative.

- $\Delta=0$ iff $\pi_*\nu^\zeta_{\phi x}=\mu^\xi_x$ almost everywhere
  for this pair of partitions. Equivalently, $\phi(W_f(x))=W_F(\phi x)$
  for almost every $x$.
- $\Delta>0$ iff these entire leaves fail to agree for almost every $x$.

[TheoremAZero.lean](PesinBridge/TheoremAZero.lean) combines this
criterion with whole-leaf regularity. When $\Delta=0$, the section and
projection are mutually inverse in global parameters on almost every
pair of fast leaves. If the base and total diffeomorphisms have Hölder
exponents $\alpha,\beta$ for their differentials, both leaf maps are
$C^{1+\min(\alpha,\beta)}_{\mathrm{loc}}$ at **every** parameter.

[FastEntropyFormula.lean](PesinBridge/FastEntropyFormula.lean) proves
`InvariantGraphs.fast_entropy_of_spectrum` for the base alone, with **a
prescribed cut** $0<t<a$. Assume $a$ is the least exponent in $[t,\infty)$
almost everywhere. For an absolutely continuous ergodic probability the
theorem constructs a positive fast dimension $d_u$ and proves
$h_\mu(f,W_f)=\int\psi\,d\mu$ for the intrinsic log Jacobian $\psi$ below.
On almost every atom the conditional law is equivalent to the restriction
of $\mathcal H^{d_u}$ and has the explicit normalized density given below.

[TheoremAPartitions.lean](PesinBridge/TheoremAPartitions.lean) constructs
both generators without volume or entropy assumptions.
[TheoremADensity.lean](PesinBridge/TheoremADensity.lean) gives a finite
reference measure on almost every base atom and a criterion for the density
formula. [TheoremAFubini.lean](PesinBridge/TheoremAFubini.lean) derives the
first direction of conditional absolute continuity from ambient absolute
continuity. The same partitions and reference kernel enter `theoremA_formula`.

### Fast holonomy for a sequence of global chart maps

[AbsoluteHolonomy.lean](PesinBridge/AbsoluteHolonomy.lean) proves
`SmoothDynamics.Pesin.absolute_continuity_gap_holonomy` independently of
the measure and the invariant graph. In [GapSequence.lean](PesinBridge/GapSequence.lean)
the maps on $E_u\times E_s$ fix the origin. Their derivatives there are
block diagonal with fast conorm at least $e^a$, slow norm at most $e^b$,
and uniform bounds on the derivative and its inverse. Both nonlinear
remainders have Lipschitz constant at most $\delta$ and the derivative
has $\beta$-Hölder constant at most $\delta$, with $0<\beta\leq1$.

For $\max(0,b)<t<a$ and sufficiently small $\delta$, each pair of
parallel sections at $u,v$ admits a unique homeomorphism $H$ of the slow
coordinates. Write $P_n$ for the composition going back $n$ steps.
The equation $H(x)=y$ is equivalent to
$\sup_{n\geq0}e^{tn}\|P_n(u,x)-P_n(v,y)\|<\infty$.
The supremum is at most $\|u-v\|$. For any fixed bound on $\|u-v\|$,
one constant $J$ works for every sequence with the same parameters,
every Haar measure $\kappa$ and every subset $U$ of the slow space.

$$
\kappa(H(U))\leq J\kappa(U),\qquad
\kappa(H^{-1}(U))\leq J\kappa(U).
$$

[SequenceZoom.lean](PesinBridge/SequenceZoom.lean) multiplies the coordinates
at time $-n$ by $e^{\sigma n}$ for $\max(0,b)<\sigma<t$. This lowers both
rates by $\sigma$ and makes Castro's graph transform and projected Jacobian
bounds applicable even when $b>0$. [GapPartner.lean](PesinBridge/GapPartner.lean)
matches the oldest slow coordinate of a finite orbit segment, then uses
cone estimates and compactness. [GapHolonomy.lean](PesinBridge/GapHolonomy.lean)
and [HolonomyLimit.lean](PesinBridge/HolonomyLimit.lean) give uniform
finite-time comparisons, uniqueness and the passage to arbitrary sets.

### Transverse volume estimates on the manifold

[GapFubini.lean](PesinBridge/GapFubini.lean) chooses a tracking rate
inside the gap, below the entropy cut. [FrameFubini.lean](PesinBridge/FrameFubini.lean)
then proves the [FastFubini](PesinBridge/FastFubini.lean) property. A Borel
set whose intersection with every fast leaf has zero $d_u$-dimensional
Hausdorff measure is $\mu$-null. The proof uses finite orbit segments.

1. [ReturnScale.lean](PesinBridge/ReturnScale.lean) and
   [AlignedBox.lean](PesinBridge/AlignedBox.lean) select a positive measure
   family of plaques in one chart. [ReturnAnchors.lean](PesinBridge/ReturnAnchors.lean)
   allows approximation by centers with compatible frames.
   [ReturnRealization.lean](PesinBridge/ReturnRealization.lean) realizes
   the chart maps along each return segment. Control at its two endpoints
   and tempered bounds in between suffice.
2. [ReturnPacking.lean](PesinBridge/ReturnPacking.lean) compares pairs on
   a common transversal. When their source neighborhoods intersect,
   [the slow cone estimate](PesinBridge/SlowCone.lean) controls the weighted
   orbit distance by the separation of the return points in one Euclidean
   chart. [TerminalComparison.lean](PesinBridge/TerminalComparison.lean)
   and [TerminalPacking.lean](PesinBridge/TerminalPacking.lean) select a
   finite cover with multiplicity bounded independently of the return time.
3. [RecurrentSlices.lean](PesinBridge/RecurrentSlices.lean) gives a positive
   lower bound on the transverse volume of returns infinitely often on a
   positive measure set of levels. [RecurrentComparison.lean](PesinBridge/RecurrentComparison.lean)
   shows that null reference labels would contradict this bound. Ergodicity
   extends the conclusion from the box to the whole space.
   [FubiniAtoms.lean](PesinBridge/FubiniAtoms.lean) passes to conditional
   laws using [countability of labels along leaves](PesinBridge/TubeCountable.lean).

[TheoremAPacking.lean](PesinBridge/TheoremAPacking.lean) and
[TheoremABox.lean](PesinBridge/TheoremABox.lean) remain available as
intermediate criteria. With [positive chart densities](PesinBridge/SmoothVolumeClass.lean),
[LocalComparison.lean](PesinBridge/LocalComparison.lean) also accepts a
transverse null-set estimate or an
[averaged tube estimate](PesinBridge/AveragedTube.lean).

### Intrinsic Jacobian and distortion

For $T_n(x)=\operatorname{Tube}(f,t,1/(n+1),x)$,
[TubeRatio.lean](PesinBridge/TubeRatio.lean) defines a measurable
`tubeLogJacobian` using ambient Hausdorff volumes. On typical fast leaves,

$$
\psi(x)=\log\lim_{n\to\infty}
\frac{\mathcal H^{d_u}(f(T_n(x)))}{\mathcal H^{d_u}(T_n(x))}.
$$

[TubeRatioLimit.lean](PesinBridge/TubeRatioLimit.lean) uses the intrinsic
leaf topology to prove convergence. In [IntrinsicArea.lean](PesinBridge/IntrinsicArea.lean),
`ae_tube_jacobian` identifies $e^\psi$ with the tangential Jacobian at
**every parameter** of a suitable immersion for almost every center.
`fastFubini_of_spectrum` gives the one-step change of variables on entire
leaves together with the Fubini property.

[PointwiseHolder.lean](PesinBridge/PointwiseHolder.lean) compares consecutive
transported areas. [JacobianBlock.lean](PesinBridge/JacobianBlock.lean)
uses finite tube volume and positive local mass on the graph of each
forward observable to obtain a positive measure block. For uniform
$r,\gamma,D>0$ and $C\ge0$, each center $z$ in the block, each
$w\in\operatorname{Tube}(f,t,r,z)$ and every $j\ge0$ satisfy

$$
|\psi(f^jz)-\psi(f^jw)|\le C e^{Dj} d(f^jz,f^jw)^\gamma.
$$

[ReturnDistortion.lean](PesinBridge/ReturnDistortion.lean) and
[BlockJacobian.lean](PesinBridge/BlockJacobian.lean) use sublinear waiting
times to obtain a backward growth rate below $\gamma t$. This makes the
[distortion series](PesinBridge/JacobianDistortion.lean) summable on
bounded tubes. [AtomBound.lean](PesinBridge/AtomBound.lean) proves
integrability of $\psi$ and assembles the
[VolumeJacobian](PesinBridge/VolumeJacobian.lean) data.

### Density and entropy

[FastDensity.lean](PesinBridge/FastDensity.lean) applies Castro's
shrinking-atom criterion. Writing $K_x$ for the reference on the atom,
the resulting density is

$$
W_x(y)=\exp\!\sum_{n\ge1}(\psi(f^{-n}x)-\psi(f^{-n}y)),\qquad
Z_x=\int W_x\,dK_x,\qquad \mu_x^\xi=\frac{W_x}{Z_x}K_x.
$$

[JacobianEntropy.lean](PesinBridge/JacobianEntropy.lean) computes the
one-step information as $\psi(x)+\log Z_x-\log Z_{fx}$ and proves
$h_\mu(f,W_f)=\int\psi\,d\mu$ without assuming integrability of $\log Z$.
The earlier [TheoremAEntropy.lean](PesinBridge/TheoremAEntropy.lean)
also accepts an existing base partition with bounded finite conditional
entropies and full local conditional support. Neither route assumes
absolute continuity upstairs.

### Reusable steps

- [FastGeneration.lean](PesinBridge/FastGeneration.lean) uses recurrence
  of the conditional pair measure to prove generation from backward
  asymptoticity within the atoms.
- [LiftLabel.lean](PesinBridge/LiftLabel.lean) codes the lifted atoms by
  conditional laws. [GraphSubordinate.lean](PesinBridge/GraphSubordinate.lean)
  checks both inclusions defining subordination on a conull Borel set.
- [FiniteRate.lean](PesinBridge/FiniteRate.lean) identifies expected
  information with the supremum of finite conditional entropies.
  [EntropyRigidity.lean](PesinBridge/EntropyRigidity.lean) propagates the
  equality case of the logarithmic inequality to all cylinders.
- [PartialEntropy.lean](PesinBridge/PartialEntropy.lean) proves that the
  rate is independent of the increasing subordinate label by calculating
  a joint cylinder mass in two orders. The resulting transfer function
  need not be integrable. [EntropyGap.lean](PesinBridge/EntropyGap.lean)
  proves uniqueness of realized rates across cuts in one open spectral gap.
- [SupportGerm.lean](PesinBridge/SupportGerm.lean) and
  [SaturationLaws.lean](PesinBridge/SaturationLaws.lean) pass from
  conditional invariance to a graph neighborhood and then to entire leaves.

The endpoint above addresses Theorem A of
[A nonuniform non-fractal invariance principle](https://jiesongzhang.github.io/jzm/2612.0001/)
for connected manifolds. It uses the explicit submersion and absolute
continuity hypotheses stated above. The general smooth Ledrappier–Young formulas remain open in this project.

## Build and verification

Run in `extensions/pesin` with Git, elan and Python 3 installed.

```sh
lake exe cache get
python tools/compact.py
lake --packages=.lake/compact.json build
lake --packages=.lake/compact.json env lean -DwarningAsError=true test/Axioms.lean
lake --packages=.lake/compact.json env python tools/replay.py
```

All 3,103 declarations in 335 source modules passed the axiom audit and all
335 modules passed separate kernel replay. See [verification](verification/).

Use `import PesinBridge` in this project. The axiom audit includes all
declarations in the extension and the three original `InvariantGraphs`
modules. The replay script checks one module per process starting from its
imports. The root CI tests the core library. The above checks are separate.

## Dependencies and provenance

The extension uses the root package by relative path. It depends on
[M. M. Castro's project](https://github.com/Manzatto/exponencial_mixing_implies_wip_for_SRB_measures/tree/c1d64fefda04df5a24ee4cdb93ed32deb82dcb69)
for adapted frames, charts, graph transforms, immersion, area and density results.
The `ErgodicTheory` modules supplied by that dependency suffice for the
tangent spectrum results used here. The original paper modules provide
the set-theoretic definition of a fast leaf and earlier interfaces.

The tested configuration uses a private build copy of the external dependency.
[compact.py](tools/compact.py) narrows nine umbrella imports, replaces the SRB
module’s Section2EM import with the kernel API and adds the Hausdorff
measure and Portmanteau imports. Four explicit Mathlib imports supply
kernel definitions, contractions, geometric sums and the linear arithmetic
preprocessor for the chart and holonomy modules. All external mathematical
declarations and proofs are unchanged. See the [import hashes](verification/imports.txt). No upstream
source is copied into this repository. A full build with the original
umbrella imports was not tested. The extension was developed with OpenAI Codex.
