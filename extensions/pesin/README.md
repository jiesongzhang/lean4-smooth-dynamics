# Pesin fast leaves and projections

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

This work addresses the geometric part of
[A nonuniform non-fractal invariance principle](https://jiesongzhang.github.io/jzm/2612.0001/).
The zero-dimensional fast case, measurable families of parametrizations,
general smooth Ledrappier–Young theory and the implication from zero partial
entropy loss to local graph containment remain outside the results here.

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
