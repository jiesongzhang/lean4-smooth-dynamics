# Invariant graphs with geometric Ledrappier–Young flags

[双向编码的证明及适用范围](Rectangles.zh.md) · [Flag build and replay](verification/flags.txt)

[Theorem B](TheoremB.lean) and the [center graph application](CenterJoint.lean) use the independent [Ledrappier–Young project](https://github.com/jiesongzhang/lean4-ledrappier-young/tree/7e739815c8ce878f4c448c3c579556e58e63056e). Both results have explicit geometric hypotheses. The unrestricted smooth flag and local product theorems remain open in this development.

## Geometry and counting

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
hyperbolic measures is open here.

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

## Center graphs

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

## Hypotheses still needed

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

To include `CenterJoint`, first build the [Pesin extension](../pesin/README.md#build-and-verification)
with its compact import configuration. Reuse the two checkouts above.

```sh
cd extensions/pesin
lake --packages=.lake/compact.json build Mathlib.Analysis.PSeries Mathlib.MeasureTheory.Function.Floor
lake --packages=.lake/compact.json env python3 ../ly-graphs/check.py ../../.lake/ly-check ../../.lake/et-check
```

The [check script](check.py) verifies [the selected external source files](sources.txt) and builds the required modules. Castro's project already includes part of ErgodicTheory. The script combines existing objects with the additional entropy and dimension modules in a temporary search path, avoiding a second copy of the existing modules. Set the environment variable JOBS to limit compilation and replay concurrency. It defaults to three.

The [flag audit](test/Flags.lean) covers all declarations in the 27 flag
application modules. The default check also runs the [joint audit](test/Axioms.lean)
for the original ten modules together with the Pesin extension.
[flags.txt](verification/flags.txt) records the independent check of the
rectangle results. [check.txt](verification/check.txt) is the earlier joint
check at `8c8a9c7`. These are local checks and do not replay all of mathlib.

This extension adapts material from the original JZM 2612.0001 Lean project and was developed with OpenAI Codex. The external repositories retain their own licenses.
