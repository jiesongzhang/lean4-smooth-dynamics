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

[TheoremAEntropy.lean](PesinBridge/TheoremAEntropy.lean) proves
`InvariantGraphs.theoremA_entropy` for the continuous section above. It
selects a common spectral cut before any partitions are supplied. Given
a base partition as specified below, it constructs an increasing
subordinate generator for the graph measure. The loss of partial
entropy from the base to the graph is nonnegative.

- Zero loss is equivalent to equality of the projected graph conditional
  and the base conditional almost everywhere for this pair of labels.
  It is also equivalent to the section mapping almost every entire base
  fast leaf onto its lifted fast leaf.
- Positive loss is equivalent to failure of that equality of leaves at
  almost every center.

[LossDichotomy.lean](PesinBridge/LossDichotomy.lean) spells out
`BasePartition`. Its standard Borel label is measurable and increasing.
Almost every atom is contained in the fast leaf and contains a backward
tube of positive radius. The one-step conditional Shannon entropies of
all finite codings have a common upper bound. The base conditional has
full support near its center in leaf coordinates, expressed by
`TubeSupport`. This is stronger than support at the center alone. No
absolute continuity of the graph conditionals is assumed.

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
Constructing the required base partition from smooth volume, extending the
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

Use `import PesinBridge` in this project. The axiom audit includes all
declarations in the extension and the three original `InvariantGraphs`
modules. The replay script checks one module per process starting from its
imports. The root CI tests the core library. The above checks are separate.

## Dependencies and provenance

The extension uses the root package by relative path. It depends on
[M. M. Castro's project](https://github.com/Manzatto/exponencial_mixing_implies_wip_for_SRB_measures/tree/c1d64fefda04df5a24ee4cdb93ed32deb82dcb69)
for adapted frames, charts, graph transforms and the immersion construction.
The `ErgodicTheory` modules supplied by that dependency suffice for the
tangent spectrum results used here. The original paper modules provide
the set-theoretic definition of a fast leaf and earlier interfaces.

The tested configuration uses a private build copy of the external dependency.
[compact.py](tools/compact.py) narrows seven umbrella imports and adds one
Hausdorff measure import, leaving all mathematical declarations and proofs
unchanged. See the [import hashes](verification/imports.txt). No upstream
source is copied into this repository. A full build with the original
umbrella imports was not tested. The extension was developed with OpenAI Codex.
