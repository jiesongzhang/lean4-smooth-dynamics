# Invariant graphs with geometric Ledrappier–Young flags

[正反向计数](Neutral.zh.md) · [相对维数](Relative.zh.md) · [同半径的逐点极限](Pointwise.zh.md) · [定理 D](CenterGraphs.zh.md) · [第 6 节](Examples.zh.md) · [猫映射的快熵](CatEntropy.zh.md) · [Joint audit](verification/all.txt)

## Where to start

| Result | Main entry | Scope |
| --- | --- | --- |
| Theorem B | [theoremB_pointwise](TheoremBPointwise.lean) | Relative ball estimates at equal radii, with vertical neutral multiplicity |
| Theorem B, original formulation | [theoremB_general](TheoremBGeneral.lean) | Lower bound with the maximum of the gains and equality for hyperbolic lifts |
| Conditional invariance | [conditional_invariance_of_dimension](ConditionalTransport.lean) | Arbitrary ergodic lift, a spectral gap and equality of lower dimensions |
| Center graphs on the torus | [theoremD_arc_length](TheoremDArcLength.lean) | Both signs, from the matrix and a uniform neighborhood of the product |
| Local estimates | [theoremD_local](TheoremDLocal.lean) | Open regions, positive-mass sets and angular density in base balls |
| Fourier family | [fourier_examples](FourierExamples.lean) | Smooth projective maps, all fast cuts below the expanding rate, sharp exponents and box dimension |
| Cat map | [sharp_entropy](TheoremBBridge/ExampleSharpEntropy.lean) | Entropy loss and exact dimension of the Haar graph measure |
| Angular oscillation | [PositiveConclusion.angle and NegativeConclusion.angle](TheoremDAngle.lean) | The exponent for the unoriented angle on the intrinsic fast-leaf balls |

## Relative dimension at the same radius

Let $F$ on $Y$ and $T$ on $X$ be diffeomorphisms of compact Riemannian manifolds with locally Hölder derivatives in charts. Let $\pi$ be a $C^1$ submersion satisfying $\pi F=T\pi$. Let $\nu$ be an ergodic probability upstairs, $\mu=\pi_*\nu$, $G=G^++G^-$ and $m=m_Y-m_X$, the difference of the two multiplicities of the zero Lyapunov exponent. Write

$$
\Delta_y(r) = \frac{\log\nu(B(y,r))-\log\mu(B(\pi y,r))}{\log r}.
$$

For $\nu$-almost every $y$ the formal result is

$$
G \le \liminf_{r\downarrow0}\Delta_y(r)
\le \limsup_{r\downarrow0}\Delta_y(r) \le G+m .
$$

[TheoremBSum](TheoremBSum.lean) and [TheoremBRelative](TheoremBRelative.lean) give the corresponding bounds for Hausdorff dimensions. The lower bound adds the two gains without a hyperbolicity assumption. The upper bound loses only the dimension of the vertical part of the neutral space. For an ergodic probability in this setting, the infima over positive-mass and full-mass Borel sets agree by [ergodic_dimension](TheoremBBridge/ErgodicDimension.lean).

[VerticalZero](TheoremBBridge/VerticalZero.lean) identifies $m=0$ with almost sure absence of zero from the vertical spectrum. In that case the **difference** of the logarithmic mass quotients tends to $G$. The extension has local dimension $s+G$ if and only if the base has local dimension $s$ at the corresponding point, almost everywhere and simultaneously for every $s$. The same equivalence holds for exact dimensionality. This allows neutral directions on both manifolds. No general existence of the two limits in the neutral case is inferred.

[GainIntrinsic](TheoremBBridge/GainIntrinsic.lean) proves independence of the chosen tangent comparison and additivity given comparisons for the three sides of a tower. See [Pointwise.zh.md](Pointwise.zh.md) for the quantifiers and the dilation argument, which uses no doubling assumption on the probability.

## The original statement of Theorem B

The original comparison is
[`LedrappierYoung.theoremB_general`](TheoremBGeneral.lean).
Let $F,T$ be diffeomorphisms of compact Riemannian manifolds, with
locally Hölder derivatives in charts. A $C^1$ submersion $p$ satisfies
$pF=Tp$ and pushes the ergodic probability $\nu$ forward to $\mu$.
Lean constructs both entropy flags, proves nonnegativity and the
endpoint identities for the defects, and establishes

$$
\underline{\dim}_H \nu\geq\underline{\dim}_H \mu+\max\{G^+,G^-\}.
$$

If the extension has no zero tangent rates, both measures are exact
dimensional and the **same flags** satisfy

$$
\dim_H \nu=\dim_H \mu+G^++G^-.
$$

* [NeutralFlag](TheoremBBridge/NeutralFlag.lean) obtains the two-sided
  Ledrappier–Young formula with arbitrary multiplicity of the zero
  exponent. The last positive level has full entropy. Its conditional
  dimension need not account for all the ambient dimension.
  [中性方向的证明](Neutral.zh.md) explains the separate observations
  used to recover the endpoint.
* [Spectrum](TheoremBBridge/Spectrum.lean) descends hyperbolicity and
  identifies the upstairs spectrum as the union of the base and vertical
  spectra. [SpectralFactor](TheoremBBridge/SpectralFactor.lean) matches
  each threshold with the appropriate base level, including repeated
  levels and the point partition.
* [LeafSpectrum](TheoremBBridge/LeafSpectrum.lean) improves backward
  contraction within a spectral gap. [ProjectedProfile](TheoremBBridge/ProjectedProfile.lean)
  turns this into the positive conditional mass required by the
  partial entropy comparison.
* [TheoremBSmooth](TheoremBSmooth.lean) proves the lower bound without
  using additivity. Equality of finite lower dimensions forces equality
  of all partial entropies in both directions.
* [TangentDirection](TheoremBBridge/TangentDirection.lean) and
  [TerminalLaw](TheoremBBridge/TerminalLaw.lean) supply the geometric
  input to [the counting argument](Counting.zh.md). In particular
  `hyperbolic_exact_dimension` proves local addition on one manifold
  independently of any factor. The forward and backward observations
  may differ.

This uses the [Ledrappier–Young project](https://github.com/jiesongzhang/lean4-ledrappier-young/tree/71467ae9fb1c76111f6a037cc51f642bab5eacc7).
[TheoremBExact](TheoremBExact.lean) is a separate hyperbolic entry point.
The general comparison uses no ambient product theorem for neutral measures.

The dimension of the base is automatically finite by
[AmbientBound](TheoremBBridge/AmbientBound.lean). For a hyperbolic
base, [TheoremBBase](TheoremBBase.lean) is a shorter proof of the additive
lower bound with $G^+ + G^-$ in place of the maximum. The extension
can still have a zero exponent. The argument uses the lower estimate
by the sum of the two flag dimensions upstairs and exact dimension
downstairs.

## Section 4 and measurable sections

[ConditionalTransport](ConditionalTransport.lean) proves conditional invariance for an arbitrary ergodic lift over a smooth submersion of positive fiber dimension between compact connected smooth Riemannian manifolds. The diffeomorphisms have Hölder derivatives. A positive base exponent $a$ is strictly above all vertical exponents almost everywhere. Equality of the two lower Hausdorff dimensions yields an interval $(\sigma,a)$ with $\sigma>0$ above all vertical rates. For each cutoff in this interval the fast entropies agree and there is one jointly measurable inverse on the fast leaves. For every increasing subordinate base label $b$ there is an increasing subordinate refinement $d$ upstairs with

$$
\pi_*\nu_z^d=\mu_{\pi z}^b,\qquad
\nu_z^d=(L_t(z,\cdot))_*\mu_{\pi z}^b
$$

almost everywhere. The map $L_t$ is chosen before $b$. The conull sets for conditional probabilities may depend on the label.

[MeasurableSection](MeasurableSection.lean) proves the measurable
invariant section corollary. The systems are compact connected
Riemannian manifolds with Hölder differentiable dynamics in both
directions. A positive base exponent lies above every vertical
exponent. For a smooth submersion with positive fiber dimension and
a measurable equivariant section, equality of lower Hausdorff dimensions
gives a single jointly measurable lift. At almost every center the
section agrees with it for almost every conditional partner, for each
increasing subordinate label. Agreement is understood with respect to the conditional probabilities.

[EqualCut](TheoremBBridge/EqualCut.lean) compares partial entropy at
the same cut in the tangent and Pesin descriptions. [GraphConditional](TheoremBBridge/GraphConditional.lean)
characterizes equality by the projected conditional probabilities.
[GraphLabels](TheoremBBridge/GraphLabels.lean) handles subordination
on a set of full measure.

## Geometry and counting

[BowenShift](TheoremBBridge/BowenShift.lean) applies the counting
method to ergodic joinings of two-sided shifts at arbitrary positive
integer speeds. The projection formulas and equality criteria use
the coordinate entropy rates. See [多速度符号系统](Bowen.zh.md).

* [BowenDimension](TheoremBBridge/BowenDimension.lean) proves exact
  dimension $h/a+h/b$ from the forward and backward orbit bounds
  in [BowenGeometry](TheoremBBridge/BowenGeometry.lean). For a measurable
  factor with the same two rates the gain is $(h_1-h_2)(1/a+1/b)$.
  [BowenUniform](TheoremBBridge/BowenUniform.lean) derives the orbit
  bounds from local metric estimates and a bracket. [BowenPlaques](TheoremBBridge/BowenPlaques.lean)
  identifies the resulting partitions with other subordinate labels.
* [CountingDimension](TheoremBBridge/CountingDimension.lean) gives an
  alternative sufficient condition for additivity. Two small balls that
  see a common future word and a common past word must have nearby centers
  on the regular patch. The witnesses may be different. The test permits
  a countable cover and requires no choice of word coarsenings.
  [CountingProduct](TheoremBBridge/CountingProduct.lean) proves that the
  marginal costs add via [weighted incidences](TheoremBBridge/CountingIncidence.lean)
  and a [Fubini estimate](TheoremBBridge/CountingTransfer.lean).
* [CrossWord](TheoremBBridge/CrossWord.lean) proves that a finite future
  word has its ordinary mass rate even when conditioned on the entire
  past of a different finite observation. No generating property is needed.

## Factor comparison

* [FactorComparison](TheoremBBridge/FactorComparison.lean) proves that partial entropy upstairs can exceed the corresponding base value by at most the relative Kolmogorov–Sinai entropy. A positive conditional probability of the projected base label suffices.
* [FactorDimension](TheoremBBridge/FactorDimension.lean) transfers differences of conditional dimensions to lower Hausdorff dimensions via ball estimates. It permits neutral directions and requires no local product formula.
* In [TheoremB](TheoremB.lean), `FactorFlag.ofGeometry` constructs the profiles from the geometric comparison and local projection of plaques. `theoremB` proves the nonnegative defects, the terminal identities and the lower bound involving the larger of the two gains. `theoremB_exact` needs local dimension identities on both spaces to add the forward and backward gains.

### Exact dimensions from two-sided coding

[TheoremBRectangles](TheoremBRectangles.lean) proves `theoremB_rectangles`. For a
factor with two flags, ergodicity upstairs and a coding on each space imply
exact dimensionality of both measures and

$$
\dim_H \nu = \dim_H \mu + G^+ + G^-.
$$

Two terminal labels must locally agree on a conull set with the past and the
future of a common finite observation. Coarsen the words on $[0,n]$ and
$[-n,0]$ separately. For some $c>0$ their joint cell at almost every centre
must contain and be contained in balls of radii $e^{-cn+o(n)}$ relative to
that set. The two error terms can differ and depend on the centre. Empty
flags use point partitions. Constructing such cells for general smooth
hyperbolic measures is open here. The proof in [TheoremBExact](TheoremBExact.lean) bypasses this coding requirement.

* [WordRate](TheoremBBridge/WordRate.lean) obtains both ordinary and conditional
  word rates. [BlockProduct](TheoremBBridge/BlockProduct.lean) compares the
  likelihoods of a coarsening under different conditioning algebras. This
  proves additivity of the two rates for the joint cell.
* [Rectangles](TheoremBBridge/Rectangles.lean) derives the conditional mass
  rates from the metric inclusions, then recovers the ambient dimension through
  all radii. [LocalTrace](TheoremBBridge/LocalTrace.lean) and
  [DiagonalDimension](TheoremBBridge/DiagonalDimension.lean) allow a change
  of local labels and passage from conditional samples to their centres.
* [FastProjection](TheoremBBridge/FastProjection.lean) gives
  `FactorFlag.ofFastProfiles`. At each common cut the upper atom must locally
  lie in the fast leaf and the base atom must contain a weighted backward
  tube in that leaf, modulo conull sets. A Lipschitz factor and continuity of
  the inverse base map give positivity of the observed base label.
* [ShiftDimension](TheoremBBridge/ShiftDimension.lean) proves the full
  ambient formula $2h/\log 2$ for every ergodic probability on a finite
  two-sided shift with the dyadic prefix metric. For measurable factors of
  these shifts the dimension difference is twice the relative entropy
  divided by $\log 2$. This application uses no flag or coding hypotheses.

## Theorem D on the three-torus

[TheoremDArcLength](TheoremDArcLength.lean) starts from an integral invertible two by two matrix whose complex spectrum avoids the unit circle. It constructs a uniform $C^1$ neighborhood of the product with the identity on the circle. The [first-jet distance](TheoremBBridge/TorusWindow.lean) controls displacement and the derivative in the global flat frame.

For a $C^2$ diffeomorphism in this neighborhood, [theoremD_final](TheoremBBridge/CUFinal.lean) constructs a unique splitting in the stated rate windows, the center circles, a leaf conjugacy and both families of strong arcs before a measure is chosen. The construction of [local surfaces](CUGeometry.zh.md) now supplies the input to [the earlier geometric argument](Perturbation.zh.md). The projective model uses a smooth compact five-dimensional total space.

Let $\mu$ be an ergodic probability absolutely continuous with respect to flat Lebesgue measure. If the center exponent is nonzero, put $c=|\chi_c|$ and take $a=\chi_u$ for positive center exponent and $a=|\chi_s|$ for negative center exponent. The proof gives $0<2c<a$. Write $\phi(x)=(x,E^c_x)$, $\nu=\phi_*\mu$ and $\Gamma=\phi(M)$. Then

$$
\underline{\dim}_H\nu>3,\qquad
\underline{\dim}_{\rm B}\Gamma\ge3+c/a,\qquad
\lim_{r\downarrow0}\frac{\log\omega_c(x,r)}{\log r}=1-c/a
$$

at almost every center. The oscillation is the supremum of the unoriented angle on the open interval $(-r,r)$ in signed arclength along a unit-speed strong unstable or strong stable arc, respectively. [TheoremDLocal](TheoremDLocal.lean) gives the same lower box bound on each open region of positive mass and infinite three-dimensional Hausdorff measure over every set of positive mass. It also proves an angular density estimate in full base balls.

With a Hölder second derivative the graph measure is exact dimensional. [IntrinsicCenterLaw](TheoremDIntrinsic.lean) identifies its fast entropy as $h_*$ at all cutoffs in $(a-c,a)$ and as $a$ at cutoffs in $(c,a-c)$ for the appropriate time direction. It gives $c\le h_*<a$ and

$$
\dim_H\nu=3+\left(\frac{1}{a-c}-\frac{1}{a}\right)(a-h_*)\le3+\frac ca .
$$

The Hausdorff dimension of the whole graph need not follow from the dimension of its measure. See [the center graph notes](CenterGraphs.zh.md) for the quantifiers, the [center foliation](CLCenter.zh.md) and the [construction of strong arcs](SlopeUnstable.zh.md).

## Section 6 and the two Fourier examples

[FourierExamples](FourierExamples.lean) treats any integral toral automorphism with a real expanding eigenvalue $\lambda>1$ and any integer mode pairing nontrivially with its eigenvector. For $1<c_1<c_2<\lambda$, both projective skew products are smooth on the whole compact bundle and have the vertical rates $\log c_1,\log c_2$ in the affine chart along the graph. Their sharp oscillation exponents at every center are $\theta_i=\log c_i/\log\lambda$. The covering exponent of graph $i$ is exactly $3-\theta_i$.

[FamilyFlags](TheoremBBridge/FamilyFlags.lean) describes the entire fast leaf at each cut $0\le t<\log\lambda$, including both vertical endpoints. The graph maps the base leaf into the fast leaf exactly when $t<\log c_i$. Projection on the full fast leaf is bijective exactly when $t\ge\log c_2$. The graph over any set of positive Haar measure has Hausdorff dimension strictly above two. See the [proof for the Fourier family](Examples.zh.md) and the [general mass estimate](TheoremBBridge/ExampleGap.lean).

[FourierDensity](FourierDensity.lean) gives a uniform estimate at every center. For $\beta>\theta_i$ and $M>0$, the part of a base ball of radius $r$ where $|u_i-z|\le M r^\beta$ has Haar mass at most $C r^s$ for some $s>2$, uniformly in the ball center and $z$. For both the scalar series and the projective graph, the proportion of points violating any fixed $\beta$-Hölder bound tends uniformly to one. The [local concentration argument](TheoremBBridge/FamilyConcentration.lean) applies to metric targets without a lower Lipschitz hypothesis.

[FourierSeparation](FourierSeparation.lean) fixes $c_1$ and lets $c_2$ approach $\lambda$ from below. For all sufficiently large $c_2$ in this interval, the entire second graph has Hausdorff dimension strictly below the lower Hausdorff dimension of the first graph measure. This also separates the second graph from the part of the first graph over **any** set of positive Haar measure.

For $P(x,y)=(2x+y,x+y)$ and forcing $\cos(2\pi x)$, [sharp_entropy](TheoremBBridge/ExampleSharpEntropy.lean) further computes the exact dimension of the Haar graph measure in terms of its fast entropy above $\log c_i$. The [entropy notes](CatEntropy.zh.md) explain the exceptional threshold, the conditional probability calculation and the remaining gap between measure and set dimension.

## Earlier center graph entry points

[CenterSmooth](CenterSmooth.lean) proves `center_of_rates` for a
measurable section. The assumptions include the three base and five
lifted tangent rates, the base KS entropy and the smooth factor data.
The proof constructs all flags, derives the rank bounds, compares the
second forward level with the first base level, and proves zero
dimension at the fastest inverse level. There is no coding, local
product, partial entropy or inverse-singleton assumption. The first
partial entropy is independent of the chosen increasing generating
fast partition. The two endpoints in
[CenterLaw](TheoremBBridge/CenterRates.lean) are attained exactly at
$h=a$ and $h=c$, respectively. Strict gain is equivalent to $h<a$.

[CenterJoint](CenterJoint.lean) uses the same lifted probability throughout. It obtains strict Hausdorff gain from [the endpoint argument](../pesin/PesinBridge/DCenter.lean), transfers the two base entropies to the graph, and applies the factor comparison to the second forward level. [CenterFromFlag](CenterFromFlag.lean) applies `finite_flag` in both time directions. The resulting entropy and conditional dimension identities give the formula in [CenterEntropy](CenterEntropy.lean).

For $h$ the first forward partial entropy, the conclusions include

$$
c\le h<a,\qquad
D=3+\left(\frac{1}{a-c}-\frac1a\right)(a-h),\qquad
3<D\le3+\frac ca.
$$

The lifted measure is exact dimensional of dimension $D$. Equality in the upper bound holds precisely when $h=c$, equivalently when the second forward dimension increment is one. This concerns the lifted measure. It does not identify the Hausdorff dimension of the entire graph.

[CenterRectangles](CenterRectangles.lean) gives a second entry point
`center_exact_of_rectangles` for the lifted graph probability. It uses
`TwoSided.Coding` and a common forward cut. An inverse Lipschitz bound
on the base at a strictly fast inverse cut gives injectivity on the graph.
Time reversal recovers the inverse entropy from the forward entropy.
Strict gain remains an explicit input, available under the separate endpoint
hypotheses. This result uses the rate $s=a+c$.

[CenterVolume](CenterVolume.lean) derives the base entropy and fast
rate for smooth invariant volume. [CenterOrbits](CenterOrbits.lean)
combines it with the endpoint argument and verifies the dimension
formula, the strict lower bound, the lower box dimension estimate
and the oscillation limit for the same graph. It assumes the center
patch and orbitwise estimates, including the identification of the
matrix cocycle with the base derivative. Constructing that geometry
for a prescribed perturbation is a separate step.

## Hypotheses in the original center application

* The [endpoint geometry](../pesin/TheoremD.zh.md), including the typical center patch, orbitwise fiber charts and control of slope errors along strong arcs.
* Geometric flags. Their labels are increasing, separate points by future names modulo null sets and have a finite-observation past at the terminal level. At adjacent levels one needs two relative mass comparisons between balls and cylinders, with subexponential errors. See [Geometry](https://github.com/jiesongzhang/lean4-ledrappier-young/blob/7e739815c8ce878f4c448c3c579556e58e63056e/GeometricBound.lean).
* For the original `center_graph_from_geometry` entry point, the base KS entropies, a fast base observation of entropy $a$, local projection and constancy of labels, nesting, two multiplicity bounds, injectivity at the fastest inverse level on a conull set, and the local product dimension identity.

## Reproduction

Use Lean 4.36.0 on Linux. For Theorem B, the shift and the conditional
center formula, start at the repository root. The flag check can use
mathlib alone as the prebuilt dependency. It compiles the required project
modules in a temporary directory.

```sh
lake exe cache get
git clone https://github.com/jiesongzhang/lean4-ledrappier-young.git .lake/ly-check
git -C .lake/ly-check checkout --detach 7e739815c8ce878f4c448c3c579556e58e63056e
git clone https://github.com/marcmorningstar/lean4-ergodic-theory.git .lake/et-check
git -C .lake/et-check checkout --detach ae16fa3851e3ff46b64d05e3a2639662ece39863
lake env python3 extensions/ly-graphs/check.py --flags-only .lake/ly-check .lake/et-check
```

For the smooth theorem, use the newer LY revision and the additional
smooth dynamics source files it references. This also includes all of
the flag-only tests above. Run from the repository root after the setup above.

```sh
git -C .lake/ly-check checkout --detach 71467ae9fb1c76111f6a037cc51f642bab5eacc7
git clone https://github.com/jiesongzhang/lean4-smooth-dynamics.git .lake/sm-check
git -C .lake/sm-check checkout --detach 99e1b8347d9fc008fee1f16cffbc23622464620f
lake env python3 extensions/ly-graphs/check.py --flags-only .lake/ly-check .lake/et-check --smooth .lake/sm-check
```

The independent smooth build validates [source hashes](smooth-sources.txt)
and runs [the smooth audit](test/Smooth.lean). Its [log](verification/smooth.txt)
covers 574 compilation units, with only mathlib and its dependencies prebuilt.
It audited 533 flag declarations and 1,046 additional smooth declarations
and replayed all 157 application modules.

For the joint build, first build the [Pesin extension](../pesin/README.md#build-and-verification)
with its compact import configuration. Keep the three checkouts at the
smooth revisions above. On Linux the following commands build additional
prerequisites and run all application tests, including the torus and Fourier examples.

```sh
cd extensions/pesin
ulimit -s 65536
lake --packages=.lake/compact.json build \
  Mathlib.Analysis.PSeries Mathlib.MeasureTheory.Function.Floor \
  Mathlib.Topology.MetricSpace.Closeds \
  Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv \
  Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff \
  Mathlib.Analysis.Calculus.BumpFunction.InnerProduct \
  Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds \
  Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse \
  RenormalisationCLT.Pesin.RegularityReduction \
  RenormalisationCLT.Pesin.Defs.HigherRegularity \
  RenormalisationCLT.Manifold.ChartMetric
lake --packages=.lake/compact.json env python3 ../ly-graphs/check.py \
  ../../.lake/ly-check ../../.lake/et-check --smooth ../../.lake/sm-check
```

The [check script](check.py) verifies the selected sources and compiles
the applications in a temporary tree with warnings treated as errors.
Existing dependency objects on the Lean path can be reused. The script
links the parts of ErgodicTheory already present in the Pesin build with
the additional entropy and dimension modules. Set `JOBS` to control
compilation and replay concurrency. The default is three.

### Verification records

The full verification selects 560 application modules. The [joint import audit](test/All.lean) checks all 7,000 declarations from those modules, including definitions and generated declarations. The [joint output](verification/all.txt) and the [concrete model output](verification/models.txt) report the allowed axioms `propext`, `Classical.choice` and `Quot.sound`. The [model audit](test/Models.lean) covers the 199 additional modules and their 2,346 declarations. These counts overlap.

The [replay record](verification/replay.txt) covers the application modules and a separate local check of the 916 non-mathlib dependency modules in this build. The check script replays the applications. It does not attempt to replay mathlib.

Earlier verification records describe smaller checkpoints. The [joint core](verification/integration.txt) replayed 333 application modules. Pass `--core-only` to select that stage. The [supplement](verification/supplement.txt) added 28 modules for strong arcs, surfaces and angles. The 157 smooth modules are part of the joint core.

The [flag audit](test/Flags.lean) covers all declarations in the 37 flag
application modules. The default check also runs the [joint audit](test/Axioms.lean)
for the original application modules together with the Pesin extension.
[flags.txt](verification/flags.txt) records the independent check of the
rectangle results. [check.txt](verification/check.txt) is the earlier joint
check at `8c8a9c7`. These are local checks and do not replay all of mathlib.

This extension adapts material from the original JZM 2612.0001 Lean project and was developed with OpenAI Codex. The external repositories retain their own licenses.
