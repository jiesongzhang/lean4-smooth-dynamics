# Lyapunov spectra, conditional entropy and dimension

Run `lake build` from [test](../test) to compile the optional modules with the pinned ergodic theory library.

For tangent splittings and smooth factors see [BundleSpectrum.lean](BundleSpectrum.lean).
The entry points are `SmoothDynamics.Frame.oseledets_splitting` and
`SmoothDynamics.Frame.spectrum`. [ExactFlags.lean](ExactFlags.lean) gives the
corresponding matrix quotient statement. [ErgodicExamples.lean](../test/ErgodicExamples.lean)
uses the public import to compare multiplicities above the largest vertical rate.

Start with [LedrappierYoung.lean](LedrappierYoung.lean) for the two conditional dimensions and [RectangleRate.lean](RectangleRate.lean) for the probability estimate. The two observation processes may be dependent. The metric inclusions are explicit hypotheses. See [ExactDimension.lean](ExactDimension.lean) for the Hausdorff dimensions of the conditional measures, including the zero-dimensional case.

## Recovery from finite observations

The following results use natural logarithms. They work with invariant probabilities
and require no ergodicity.

- [Ambiguity](Ambiguity.lean) bounds conditional entropy by $\log M$ when at most
  $M$ symbols occur over each known label on a conull set.
- [Exceptional](Exceptional.lean) bounds the cost of recording the true symbol
  only on an exceptional set.
- [Approximate](Approximate.lean) combines the two bounds. Given a fixed finite
  observation and a tolerance, one exceptional mass threshold works for all
  measure-preserving pullbacks and all conditioning labels.
- [Recovery](Recovery.lean) proves a finite-time chain rule estimate. A common
  code is paid for once, even when it helps recover a finite test at many times.
  The stronger version retains the unused conditional entropy of the code.

The motivation comes from the finite coding arguments in Yao Tong's
[Common invariant measures and minimality for circle maps](https://arxiv.org/abs/2612.26904)
and its [Lean formalization](https://github.com/yao-tong-523/Lean-for-Common-invariant-measures-and-minimality-for-circle-maps).
The proofs here were developed independently using the conditional entropy
API of lean4-ergodic-theory.
