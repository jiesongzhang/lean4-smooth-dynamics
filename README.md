# Smooth dynamics in Lean 4

This library collects lemmas for smooth dynamics that can be used independently of any
one paper. It uses Lean 4.36.0 and mathlib v4.36.0. The core library depends directly on mathlib alone. The optional ergodic theory library also uses [lean4-ergodic-theory](https://github.com/marcmorningstar/lean4-ergodic-theory). [中文说明](README.zh.md)

## Choose an import

Use `import SmoothDynamics` for the entire core, or start with a topic below.
Each topic re-exports the original modules. Existing single-module imports still work.

| Import | Contents |
| --- | --- |
| [`SmoothDynamics.Geometry`](SmoothDynamics/Geometry.lean) | Frames, volume growth, submersions, shears and Jacobian distortion |
| [`SmoothDynamics.Hyperbolicity`](SmoothDynamics/Hyperbolicity.lean) | Derivative cocycles, growth rates, Pesin blocks, fast sets and stable graphs |
| [`SmoothDynamics.Conditioning`](SmoothDynamics/Conditioning.lean) | Conditional measures, transport, cylinder masses and past partitions |
| [`SmoothDynamics.Dimension`](SmoothDynamics/Dimension.lean) | Two observation speeds, entropy, local dimension and transverse estimates |
| [`SmoothDynamics.GraphEstimates`](SmoothDynamics/GraphEstimates.lean) | Graph measures, oscillation, packing and weighted covering bounds |

The [ergodic layer](SmoothDynamicsErgodic/README.md) builds separately from
`test/`. For the invariant graph theorems, Ledrappier–Young formula and other
applications, see the [project index and pinned builds](extensions/README.md).
[Version history](https://jiesongzhang.github.io/jzl/2612.0001/)

## Build and verify

With Git and elan installed, run the following commands in the repository root. Keep the
checked-in manifest to use the pinned revisions.

```sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true test/Examples.lean
lake env lean -DwarningAsError=true test/Axioms.lean
```

The examples test the identity dynamics, the diagonal section, conditioning on singleton
fibers, a linear saddle, periodic derivatives, conditional cylinder masses and local dimension. The audit checks declarations by source module,
including compiler-generated declarations. It allows only `propext`, `Classical.choice` and
`Quot.sound`. Explicit hypotheses in theorem statements still have to be proved in an application.

For an additional kernel replay, run `bash test/replay.sh` in Bash or Git Bash. It checks one module per process.

## A first example

```lean
import SmoothDynamics

open SmoothDynamics

example {X : Type*} [MetricSpace X] (T : X ≃ X) (τ : ℝ) (x : X) :
    x ∈ FastLeaves.leaf T τ x :=
  FastLeaves.mem_self T τ x
```

To depend on this repository from another public project, use the following Lake entry.
Replace `main` with a commit hash when an exact revision is needed.

```toml
[[require]]
name = "smoothDynamics"
git = "https://github.com/jiesongzhang/lean4-smooth-dynamics.git"
rev = "main"
```

For a local project, place both checkouts in the same parent directory. Add the
following entry to the downstream project's `lakefile.toml`, then run
`lake update smoothDynamics` and `lake build` there.

```toml
[[require]]
name = "smoothDynamics"
path = "../lean4-smooth-dynamics"
```

## Tangent splittings and volume

The following results use compact manifolds without boundary, Euclidean model spaces
and continuous Riemannian metrics. The first three modules belong to the core library.

| Module | Entry point in `SmoothDynamics` | Conclusion |
|---|---|---|
| [Frame](SmoothDynamics/Frame.lean) | `Frame.choose`, `Frame.mat_spec` | A Borel choice of frames has uniformly bounded norms and inverse norms. Derivatives of $C^1$ maps have bounded measurable coefficients. |
| [Submersion](SmoothDynamics/Submersion.lean) | `Frame.surjective_mfderiv_at` | A submersion has surjective differential, even without compactness. |
| [RiemannianVolume](SmoothDynamics/RiemannianVolume.lean) | `RiemannianVolume.euclidean_ball_bound` | Smooth positive densities in charts give $m(B(x,r))\le C r^d$ for all centers and all $r>0$ in Riemannian distance. |

The optional [BundleSpectrum](SmoothDynamicsErgodic/BundleSpectrum.lean) module uses the
two-sided matrix theorem from `lean4-ergodic-theory`. For a $C^1$ diffeomorphism $F$
with an ergodic invariant probability, `SmoothDynamics.Frame.oseledets_splitting`
constructs a splitting in the tangent spaces. The spaces are measurable in the selected
frames and equivariant under $DF$. Their dimensions are constant almost everywhere.

Suppose $\pi F=f\pi$ for a $C^1$ submersion with positive-dimensional fibers and
$C^1$ diffeomorphisms $F,f$. The theorem `SmoothDynamics.Frame.spectrum` gives, on one
conull set for all real $\lambda$,

$$
D\pi_z E^F_\lambda(z)=E^f_\lambda(\pi z),\qquad
m_F(\lambda)=m_f(\lambda)+
\dim(E^F_\lambda(z)\cap\ker D\pi_z).
$$

The equality includes repeated rates. For every cutoff above the largest vertical
exponent, the differential restricts to an isomorphism of the corresponding fast sums.
One may observe $F$ through any measurable semiconjugacy from an invertible ergodic
probability system. See the [examples](test/ErgodicExamples.lean) for the identity
observation and the [optional build](#optional-ergodic-theory-modules) for verification.

## Partitions, rates and stable graphs

| Module | Entry points | What is proved |
|---|---|---|
| [BoundaryClearance](SmoothDynamics/BoundaryClearance.lean) | `ae_summable_layers`, `exists_fine_label` | Integrating over radii gives summable boundary layers. Compactness and a finite invariant measure give arbitrarily fine finite observations with all-time clearance. |
| [Subordinate](SmoothDynamics/Subordinate.lean) | `refinement`, `generating_of_injOn`, `exists_subordinate` | The next past refinement adds one symbol. Separation on a conull set gives generation. Under local uniform backward contraction, past atoms contain relative neighborhoods in the contracting sets and lie in those sets. |
| [DerivativeCocycle](SmoothDynamics/DerivativeCocycle.lean) | `fderiv_semiconj`, `map_ker_eq`, `map_eq_of_growth_fst` | Derivative iterates intertwine and transport vertical kernels. For a product projection the two-sided growth estimates follow from the projection, given the regular splittings. |
| [ConditionalTower](SmoothDynamics/ConditionalTower.lean) | `ae_bind_condExpKernel`, `ae_restrict_fiber` | Disintegration through nested labels gives a measure identity for restrictions to finer fibers, including zero-mass fibers. |
| [ConditionalTransport](SmoothDynamics/ConditionalTransport.lean) | `ae_map_condExpKernel`, `ae_map_law` | A measure-preserving factor pushes the conditional law for the pullback to the target law, simultaneously for all measurable tests. |
| [ConditionalCylinder](SmoothDynamics/ConditionalCylinder.lean) | `ae_add`, `ae_product` | Refined atom masses obey the multiplicative chain rule for increasing partitions, on one conull set for all times. |
| [InfoLimit](SmoothDynamics/InfoLimit.lean) | `infoLimit` | A finite supremum of mean information gives positive limiting probability and identifies the log integral for decreasing finite approximations. |
| [LocalDimension](SmoothDynamics/LocalDimension.lean) | `hasLocalDimension_iff_closedBall`, `HasLocalDimension.map_of_bilipschitz` | Open and closed balls, relative neighborhoods, positive normalization and bi-Lipschitz changes of coordinates preserve local dimension. |
| [StableGraph](SmoothDynamics/StableGraph.lean) | `exists_stableGraph`, `isCrossContracting_perturbation` | Two metric contraction estimates and surjectivity on each vertical fiber give a global Lipschitz stable graph in a complete product. Includes small Lipschitz perturbations. |
| [PesinBlocks](SmoothDynamics/PesinBlocks.lean) | `regular_of_sublinear`, `Regular.radius_bounds`, `exists_recurrent_block` | Two-sided sublinearity yields a slowly varying radius. Measurable data give uniform blocks with almost everywhere visits in both directions under ergodicity. |
| [EntropyDimension](SmoothDynamics/EntropyDimension.lean) | `localDimension_of_sets`, `entropy_increment` | Set masses of rate $-h$ between balls of radius rate $-\chi$ yield local dimension $h/\chi$ for $\chi>0$. Two-sided relative mass estimates give the increment identity. |

## Two expansion rates

The [two-rate theorem](SmoothDynamicsErgodic/LedrappierYoung.lean) uses a finite observation
$p$ and a slow observable $b \circ p$. The full plaque fixes the past of $p$. The fast
plaque also fixes the entire slow itinerary. Let $h_2,h_1$ be the conditional entropies
of the next symbol given the full and fast plaques, respectively. For an invertible
ergodic probability system, `SmoothDynamicsErgodic.rectangle_rate` proves that the
conditional probability of the rectangle recording $k(n)$ full and $n$ slow symbols
has negative logarithm per step tending to $h_2-(1-\theta)h_1$ for $k(n)/n\to\theta$.
This allows dependence between the two observations.

When the fast cylinders and these rectangles fit between relative metric balls
at the matching exponential scales, `SmoothDynamicsErgodic.two_rate` yields

$$
\delta_1=\frac{h_1}{\chi_1},\qquad
\delta_2=\delta_1+\frac{h_2-h_1}{\chi_2}.
$$

The [exact dimensionality lemma](SmoothDynamicsErgodic/ExactDimension.lean) identifies
both Hausdorff dimensions of the conditional laws, including zero dimension.
A general smooth application still needs suitable coding, identification of
the metric rates, and geometric estimates for the plaques.

The mathlib-only proof of the [conditional chain rule](SmoothDynamics/RectangleMass.lean)
is independent of the optional entropy package. [TransverseDimension](SmoothDynamics/TransverseDimension.lean)
also proves a lower bound $d+\alpha c$ in a space with the Besicovitch covering
property, from a fine lower dimension $d$ and projected lower dimension $c$ under
a locally $\alpha$-Hölder transverse coordinate constant on the fine plaques.
This estimate was motivated by Feng's planar proof and [its Lean implementation](https://github.com/sascha2718/lean-fractal-geometry/blob/2f3f2589cf364811ba240b2195a583cd2228f870/FractalGeometry/SelfAffine/FengLedrappierYoung.lean).
The two-rate equality above uses rectangle probabilities directly.

## Optional ergodic theory modules

[SmoothDynamicsErgodic.lean](SmoothDynamicsErgodic.lean) uses a separately pinned
[Lake project](test/lakefile.toml). The commands below run from the repository root.

```sh
cd test
lake exe cache get
lake build
lake env lean -DwarningAsError=true ErgodicExamples.lean
lake env lean -DwarningAsError=true ErgodicAxioms.lean
bash replay-ergodic.sh
```

Let $a$ be a standard Borel label with increasing partition and let $p_n(x)$
be the conditional probability given $a(x)$ of observing $a(T^n x)$ at time $n$.
The theorem `SmoothDynamicsErgodic.cylinder_rate` proves

$$
\lim_{n\to\infty}\frac{1}{n}\log p_n(x)=-h
\quad\text{almost everywhere}.
$$

It assumes an ergodic probability and a finite supremum $h$ of the conditional
entropies of the canonical finite approximations to the next label. The information
identity uses the finite conditional information theorem from the external library.
The decay rate then follows from the multiplicative identity and Birkhoff's theorem.
Generation of the full space and invertibility of the map are unnecessary here.

## Fast sets, flags and Hausdorff dimension

| Module | Entry points | What is proved |
|---|---|---|
| [FastLeaves](SmoothDynamics/FastLeaves.lean) | `mem_iff_exp_bound`, `projected_chart_bound`, `exists_closed_cover` | Strict logarithmic contraction is equivalent to an eventual exponential bound. Lipschitz factors preserve fast membership. The fast relation is Fσ for continuous inverse dynamics. |
| [QuotientFlags](SmoothDynamics/QuotientFlags.lean) | `map_eq_of_two_flags`, `multiplicity`, `fastEquiv` | A surjection respecting two opposite flags maps each rate space onto its counterpart. Ranks add along the exact sequence. Above the vertical bound the fast sums are isomorphic. |
| [GrowthTransport](SmoothDynamics/GrowthTransport.lean) | `HasRate.le_of_tempered`, `map_eq_of_growth` | Forward and backward norm comparisons with subexponential losses transport pure rates, assuming the extremal-rate test on the target splitting. |
| [ConditionalPlaques](SmoothDynamics/ConditionalPlaques.lean) | `ae_same_label`, `ae_mem_support`, `ae_projected_mass_pos` | Almost every center belongs to the support of its conditional law. A relative neighborhood in its fiber has positive conditional mass. |
| [BallVolume](SmoothDynamics/BallVolume.lean) | `chart_bound`, `of_continuous_density_charts` | Local Lipschitz coordinates with controlled densities on a compact base give a uniform upper power bound on all ball masses. |
| [GraphDimension](SmoothDynamics/GraphDimension.lean) | `lowerHD_map_eq_iInf`, `ae_not_pointwiseHolder_of_gain` | Image sets of positive outer mass determine lower Hausdorff dimension. A dimension gain obstructs pointwise Hölder regularity. |

For an a.e. measurable map into a Borel metric space, the last module gives

$$
\underline{\dim}_H(f_*\mu)=\inf_{\mu(E)>0}\dim_H f(E).
$$

In particular, if $r>0$ is fixed and $\dim_H X/r < \underline{\dim}_H(f_*\mu)$, then for
$\mu$-almost every $x$ there is no pointwise Hölder bound of order $r$ at $x$. Both the
constant and radius may vary with the point. The differentiability corollary concerns
normed vector spaces.

## Oscillation and dimension estimates

The following modules can be imported separately. The final two use the optional ergodic theory dependency.

| Module | Useful results |
|---|---|
| [ConeRates](SmoothDynamics/ConeRates.lean) | `exists_tube` constructs a neighborhood from perturbed block estimates. On a connected family, `Tube.separation` gives a witness at every sufficiently large time if uniform exponential decay fails. `Tube.improve` improves rates in a spectral gap. |
| [HolderRemainder](SmoothDynamics/HolderRemainder.lean) | `holder_remainder` and `shifted_remainder` bound a nonlinear error along a segment in moving coordinates. |
| [GraphPacking](SmoothDynamics/GraphPacking.lean) | `lowerBoxDim_graph` turns oscillation on connected pieces into a lower bound on covering numbers. `lowerBoxDim_eq_liminf` identifies the dimension with the logarithmic definition for totally bounded sets. |
| [ErgodicGraph](SmoothDynamics/ErgodicGraph.lean) | `lowerHD_map_eq_restrict` allows restriction to any measurable positive-mass set in an ergodic system with a Lipschitz factor. |
| [PartialGrowth](SmoothDynamics/PartialGrowth.lean) | `HasRate.partial_sum` preserves a positive exponential rate for sums of nonnegative terms. |
| [WeightedPlaque](SmoothDynamics/WeightedPlaque.lean) | `loss_of_holes` and `power_tail` convert finite weighted covering estimates into a power bound. |
| [TorusShear](SmoothDynamics/TorusShear.lean) | Product measure is invariant under a measurable translation in one coordinate depending on another. Applies to coordinate shears on a unit torus of any finite dimension. |
| [IntervalVelocity](SmoothDynamics/IntervalVelocity.lean) | A pointwise bound on real velocities gives a uniform difference estimate on a closed interval. |
| [JacobianDistortion](SmoothDynamics/JacobianDistortion.lean) | Hölder control along contracting orbit segments bounds the ratio of geometric means independently of time. The singular-value comparison loses one distortion factor. |
| [ReturnWindow](SmoothDynamicsErgodic/ReturnWindow.lean) | `ae_hit` gives visits in every sufficiently large interval $(ut,vt)$ for $0<u<v$. `Visits.lower` and `Visits.upper` interpolate between visits. |
| [LowerDimension](SmoothDynamicsErgodic/LowerDimension.lean) | `ae_ball_bound_of_lowerHD` gives eventual upper bounds on ball masses at every fixed exponent below the lower Hausdorff dimension. |

## Optional Pesin theory

The [fast leaf extension](extensions/pesin/README.md) constructs immersed fast
leaves at intermediate positive spectral gaps. Slower directions may expand.
For an absolutely continuous ergodic probability on a compact connected smooth
Riemannian manifold, [fast_entropy_of_spectrum](extensions/pesin/PesinBridge/FastEntropyFormula.lean)
proves the conditional density and the integral formula for fast entropy
at a prescribed spectral cut. It applies independently of a factor map.

For a smooth submersion with positive-dimensional fibers and a continuous
invariant section, assume a positive base exponent exceeds every vertical
exponent along the graph measure. With the hypotheses on the base above,
[theoremA_formula](extensions/pesin/PesinBridge/TheoremAFormula.lean)
constructs both subordinate partitions and proves nonnegative partial entropy
loss. [theoremA_zero](extensions/pesin/PesinBridge/TheoremAZero.lean) proves
that zero loss is equivalent to saturation of almost every entire fast leaf.
In that case the section and projection are inverse diffeomorphisms in
global leaf parameters, with locally Hölder derivatives in both directions.
Positive loss is equivalent to nonsaturation at almost every center.

[theoremA](extensions/pesin/PesinBridge/TheoremA.lean) combines these results
with both dimension bounds. For positive entropy loss $\Delta$, it gives
$0<b<a$ for the maximum vertical exponent and
$\underline{\dim}_H\nu\ge k+(1/b-1/a)\Delta>k$,
$\underline{\dim}_B\Phi(M)\ge k+1-b/a$, where $k=\dim M$.
The proof estimates the probability of a graph ball using one fast foliation
and the vertical growth along the graph.

[theoremC](extensions/pesin/PesinBridge/TheoremC.lean) selects a rate $\gamma$ that is zero or a positive vertical exponent. At positive entropy loss the intrinsic oscillation has lower and upper logarithmic exponents in $[\gamma/A,\gamma/a]$, where $A$ is the largest base exponent. The lower box dimension is at least $k+1-\gamma/a$. See the [proof notes in Chinese](extensions/pesin/TheoremC.zh.md) for positivity and the pointwise rigidity criterion.

[two_graphs](extensions/pesin/PesinBridge/ExampleGraphs.lean) constructs two projective skew products over the same cat map. Their vertical spectra in the affine chart agree, yet their oscillation exponents differ at every center. The proof uses uniform two-sided power bounds. It treats the first cosine mode and computes derivatives in the affine chart. The [joint extension](extensions/ly-graphs/Examples.zh.md) treats general expanding integral data and Fourier modes, including the global smooth structure. It also computes the [Haar graph entropy and exact dimension](extensions/ly-graphs/CatEntropy.zh.md) for this cat map.

The [sequence model](extensions/pesin/PesinBridge/AbsoluteHolonomy.lean)
also gives two-sided absolute continuity between parallel transversals.
The separate Lake project keeps the default dependency list unchanged.

## Center graphs and factor comparisons

The [C¹ dimension criterion](extensions/pesin/PesinBridge/DRegularity.lean) uses smooth fast leaves only on the base. Under the vertical growth bound, absence of a dimension gain forces pointwise Lipschitz estimates on typical fast leaves. The [center application](extensions/pesin/PesinBridge/DCenter.lean) uses a typical patch and slope comparisons. The [joint extension](extensions/ly-graphs/README.md) constructs the flags for [Theorem B](extensions/ly-graphs/TheoremBGeneral.lean) from smooth factor data. Its [pointwise comparison](extensions/ly-graphs/TheoremBPointwise.lean) also handles neutral rates.

[Theorem D](extensions/ly-graphs/TheoremDArcLength.lean) starts with a hyperbolic integral automorphism of the two-torus. It gives a uniform $C^1$ neighborhood of its product with the circle identity. For $C^2$ perturbations with an absolutely continuous ergodic probability and nonzero center exponent, it gives the strict Hausdorff gain, lower box estimate and almost sure angular exponent along strong arcs. The exact dimension formula for the graph measure requires a Hölder second derivative. [Local estimates](extensions/ly-graphs/TheoremDLocal.lean) also give angular failure densities on ambient balls.

## Scope and contributions

Theorems A and C use positive-dimensional fast bands on compact connected
manifolds. Theorem A uses a direct argument at the chosen spectral cut.
The [joint comparison](extensions/ly-graphs/README.md) lists the separate
Ledrappier–Young dependencies and the hypotheses for exact dimensionality.

Small self-contained contributions are welcome. Check for an existing result in mathlib,
state the remaining hypotheses explicitly, and include an example when adding an interface.
Keep the umbrella import and the module audit up to date. Run all four commands above before
opening a pull request.

The initial Lean implementation and tests were developed with OpenAI Codex. The build
and axiom checks are reproducible. Independent mathematical review of the statements is welcome.

## License

Apache-2.0. See [LICENSE](LICENSE).
