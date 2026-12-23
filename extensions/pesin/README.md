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

### Two geometric inputs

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
Deducing the two geometric inputs from smooth volume, extending the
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

All 994 declarations in 102 source modules passed the axiom audit and all
102 modules passed separate kernel replay. See [verification](verification/).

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
module’s Section2EM import with the kernel API and adds a Hausdorff
measure import, leaving all mathematical declarations and proofs
unchanged. See the [import hashes](verification/imports.txt). No upstream
source is copied into this repository. A full build with the original
umbrella imports was not tested. The extension was developed with OpenAI Codex.
