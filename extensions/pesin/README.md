# Pesin fast leaves, projection and partial entropy

[中文说明](README.zh.md) · [Axiom audit](test/Axioms.lean) · [Proof replay](tools/replay.py)

This optional Lean 4.36.0 project studies fast unstable manifolds at an
intermediate Lyapunov gap. The total space may have **positive** exponents
below the cut. The default `SmoothDynamics` build is unchanged.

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

## Entropy and saturation in Theorem A

[TheoremAPartitions.lean](PesinBridge/TheoremAPartitions.lean) constructs
both increasing subordinate generators under the smoothness, spectral
and continuous-section hypotheses above. This step requires neither a
bound on entropy nor absolute continuity. Subordination upstairs holds
on a conull Borel set.

[TheoremADensity.lean](PesinBridge/TheoremADensity.lean) constructs an
s-finite kernel on the labels whose typical values are finite restrictions
of Hausdorff measure to the base atoms, with full local support. Two
geometric inputs, described below, then give finite partial entropies
and nonnegative entropy loss from the base to the graph.

- Zero loss is equivalent to equality of the projected graph conditional
  and the base conditional almost everywhere for this pair of labels.
  It is also equivalent to the section mapping almost every entire base
  fast leaf onto its lifted fast leaf.
- Positive loss is equivalent to failure of that equality of leaves at
  almost every center.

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

### Returning centers on the manifold

[theoremA_packing](PesinBridge/TheoremAPacking.lean) constructs a positive
compact subfamily of the plaques below. [TrackedSubbox.lean](PesinBridge/TrackedSubbox.lean)
identifies the past orbit in the moving charts on each plaque. At any fixed
depth a finite open cover allows nearby plaques to use the same sequence
and initial chart. The cover may depend on the depth.

For $\mu\ll\mathcal H^k$, [ReturnPacking](PesinBridge/RecurrentComparison.lean)
at one reference level suffices for conditional absolute continuity. For
each positive compact subset of centers and almost every horizontal level,
the following data must exist at all sufficiently large depths.

- The sum of the volumes of finitely many compact targets must reach a
  fixed positive fraction of the transverse volume of the returning centers.
- In each [packet](PesinBridge/PatchCover.lean), the target points must
  pair with reference labels on two parallel sections after a common
  affine change with $\|A-I\|\leq1/4$. The pairs track through that depth.
- The regions containing the eligible finite-time neighbors on the source
  section must have almost everywhere bounded multiplicity. The bound and
  fraction may depend on the compact subset and level, but are uniform in depth.

[RecurrentSlices.lean](PesinBridge/RecurrentSlices.lean) supplies a positive
measure of levels with positive returning volume bounded away from zero
infinitely often. The comparison maps and their determinant bounds are proved.
Deriving the required coordinate alignment and packing from finite covers
is still open. With the tangential data described below, the theorem also
gives the conditional density, entropy and saturation conclusions.

### Obtaining the multiplicity bound from local estimates

[TerminalComparison.lean](PesinBridge/TerminalComparison.lean) proves
`FastBox.returnPacking_of_terminal`. On a compact returning slice, give each
center $x$ a packet for the closed $d$-ball of radius $r$ with source
region $W_x$. Here $d$ is continuous, symmetric and zero on the diagonal.
For intersecting $W_x,W_y$ it suffices to have terminal coordinates
$z_x,z_y\in\mathbb R^k$ satisfying

$$
d(x,y)\le L\|z_x-z_y\|,\qquad \|z_x-z_y\|\le Lr .
$$

Only $L$ needs to be uniform in depth. [SeparatedCenters.lean](PesinBridge/SeparatedCenters.lean)
selects finitely many centers more than $r$ apart whose closed neighborhoods
cover the entire slice. [TerminalPacking.lean](PesinBridge/TerminalPacking.lean)
bounds the multiplicity by counting points more than $r/L$ apart in a
ball of radius $Lr$. This gives the full returning mass in the sum.

[TerminalOrbit.lean](PesinBridge/TerminalOrbit.lean) uses the distance
$\max_{0\le i\le n}e^{-c(n-i)}\operatorname{dist}(P_i x,P_i y)$ for a
family of continuous orbit maps. For two points on one affine section,
[SlowCone.lean](PesinBridge/SlowCone.lean) bounds the coordinate difference
at depth $i$ by $e^{\ell(n-i)}$ times the difference at depth $n$.
This absorbs a chart factor $B e^{\varepsilon(n-i)}$ if $\ell+\varepsilon\le c$.
Applying this criterion to the actual plaques still requires the local
packet on each closed neighborhood, a common terminal coordinate for
the source regions, and compatible charts with these bounds for intersecting
pairs.

### A local criterion on one family of plaques

[TheoremABox.lean](PesinBridge/TheoremABox.lean) gives `InvariantGraphs.theoremA_box`.
At the selected gap the theorem constructs a compact family of plaques,
both partitions and the reference kernel before any transverse or
Jacobian estimate is supplied.

**Plaque coordinates.** [FastBoxConstruction.lean](PesinBridge/FastBoxConstruction.lean)
selects a compact set $A$ of positive measure and a compact window $B$
in one bi-Lipschitz chart $(p,\rho)$. For $x\in A$ the point $q(x,u)$
is on the fast plaque of $x$ and has horizontal coordinate $u$.
This parametrization is continuous on $A\times B$. Plaques agreeing
at one level agree throughout $B$. The construction needs no measurable
choice of full immersed leaves. [BoxHolonomy.lean](PesinBridge/BoxHolonomy.lean)
constructs the homeomorphisms of compact label sets
$H_{s,u}(\rho(q(x,s)))=\rho(q(x,u))$. For fixed $s$ the holonomy is
jointly continuous in $u$ and the source label.

**Absolute continuity.** [Positive chart densities](PesinBridge/SmoothVolumeClass.lean)
give equivalence of the base measure and ambient Hausdorff volume.
[LocalComparison.lean](PesinBridge/LocalComparison.lean) proves that either
of the following tests suffices for conditional absolute continuity.

- Transfer compact null sets from one fixed transversal to almost every
  target level on the corresponding slices of $A$.
  [BoxApproximation.lean](PesinBridge/BoxApproximation.lean) reduces this to
  injective approximations with bounded Jacobian and vanishing missed
  target volume, or to finite covers with bounded multiplicity and volume ratio.
- Let $\nu=q_*(\mu|_A\times\mathcal H^{d_u}|_B)$ and let $T_r(z)$ consist of
  centers in $A$ whose closed backward tube of parameter $R$ meets $B(z,r)$.
  [AveragedTube.lean](PesinBridge/AveragedTube.lean) needs only fixed
  $\beta,C>0$ and arbitrarily small scales $r$ with
  $$\nu^*\{z:\mu^*(T_r(z))\le C r^{k-d_u}\}\ge\beta.$$
  The good centers may vary with the scale. This gives nonsingular overlap,
  which suffices by ergodicity. An averaged incidence bound along one
  sequence of shrinking scales also works.
  [LowerBalls.lean](PesinBridge/LowerBalls.lean) proves the necessary
  uniform lower ball bound for ambient Hausdorff volume.

**Tangential Jacobian.** Supply a measurable log Jacobian $\psi$ matching the
tangential determinant everywhere on almost every parametrized fast leaf.
On one positive block assume, for every center $z$, every $w$ in a fixed
backward tube at $z$ and every $j\ge0$,

$$
|\psi(f^jz)-\psi(f^jw)|\le C e^{Dj}d(f^jz,f^jw)^\gamma.
$$

Any fixed positive $D$ works.
[BlockJacobian.lean](PesinBridge/BlockJacobian.lean) starts at deeper
visits with sublinear waiting times to obtain a backward growth rate
below $\gamma\tau$. [AtomBound.lean](PesinBridge/AtomBound.lean) proves
integrability from the area formula, bi-Lipschitz bounds and conditional
absolute continuity. Deriving the transverse estimates and tangential
data from the general nonuniform hypotheses remains open here.

### Two intermediate geometric statements

1. [FastFubini.lean](PesinBridge/FastFubini.lean) asks that a Borel set
   null on every fast leaf for Hausdorff measure in the leaf dimension
   be null for the base probability. One measurable product chart suffices
   if its product image measure is not mutually singular to the base
   probability. Almost every parameter slice must lie on a fast leaf,
   have a Lipschitz inverse, and carry a parameter measure absolutely
   continuous with respect to Hausdorff measure of the same dimension.
   No compatibility with the partition is needed. After removal of a
   null set, each fast leaf meets only countably many labels.
   [FubiniAtoms.lean](PesinBridge/FubiniAtoms.lean) deduces one-sided
   absolute continuity of the base conditionals.
2. [VolumeJacobian.lean](PesinBridge/VolumeJacobian.lean) asks for a
   measurable integrable log Jacobian $\psi$, a one-step change of
   variables on entire leaves, and backward distortion bounds on each
   bounded tube. The Hölder constants may grow at rate $\varepsilon$
   below $\beta\tau$ and the estimates need hold only almost everywhere
   for leaf volume. [FastArea.lean](PesinBridge/FastArea.lean) gives
   the area identity when $e^\psi$ agrees with the tangential Jacobian
   on parametrized leaves. A global Hölder function satisfies the
   distortion condition.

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

This is a partial formalization of
[A nonuniform non-fractal invariance principle](https://jiesongzhang.github.io/jzm/2612.0001/).
Deducing the local tests from the paper’s hypotheses, extending the
center regularity to every point on a typical leaf, the general smooth
Ledrappier–Young formulas and the dimension bounds remain open here.

## Build and verification

Run in `extensions/pesin` with Git, elan and Python 3 installed.

```sh
lake exe cache get
python tools/compact.py
lake --packages=.lake/compact.json build
lake --packages=.lake/compact.json env lean -DwarningAsError=true test/Axioms.lean
lake --packages=.lake/compact.json env python tools/replay.py
```

All 1651 declarations in 171 source modules passed the axiom audit and all
171 modules passed separate kernel replay. See [verification](verification/).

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
