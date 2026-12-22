# Lyapunov spectra, conditional entropy and dimension

Run `lake build` from [test](../test) to compile the optional modules with the pinned ergodic theory library.

For tangent splittings and smooth factors see [BundleSpectrum.lean](BundleSpectrum.lean).
The entry points are `SmoothDynamics.Frame.oseledets_splitting` and
`SmoothDynamics.Frame.spectrum`. [ExactFlags.lean](ExactFlags.lean) gives the
corresponding matrix quotient statement. [ErgodicExamples.lean](../test/ErgodicExamples.lean)
uses the public import to compare multiplicities above the largest vertical rate.

Start with [LedrappierYoung.lean](LedrappierYoung.lean) for the two conditional dimensions and [RectangleRate.lean](RectangleRate.lean) for the probability estimate. The two observation processes may be dependent. The metric inclusions are explicit hypotheses. See [ExactDimension.lean](ExactDimension.lean) for the Hausdorff dimensions of the conditional measures, including the zero-dimensional case.
