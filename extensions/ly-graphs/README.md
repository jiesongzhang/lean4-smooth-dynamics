# Invariant graphs with geometric Ledrappier–Young flags

[Theorem B](TheoremB.lean) and the [center graph application](CenterJoint.lean) use the independent [Ledrappier–Young project](https://github.com/jiesongzhang/lean4-ledrappier-young/tree/7e739815c8ce878f4c448c3c579556e58e63056e). Both results have explicit geometric hypotheses. The unrestricted smooth flag and local product theorems remain open in this development.

## Factor comparison

* [FactorComparison](TheoremBBridge/FactorComparison.lean) proves that partial entropy upstairs can exceed the corresponding base value by at most the relative Kolmogorov–Sinai entropy. A positive conditional probability of the projected base label suffices.
* [FactorDimension](TheoremBBridge/FactorDimension.lean) transfers differences of conditional dimensions to lower Hausdorff dimensions via ball estimates. It permits neutral directions and requires no local product formula.
* In [TheoremB](TheoremB.lean), `FactorFlag.ofGeometry` constructs the profiles from the geometric comparison and local projection of plaques. `theoremB` proves the nonnegative defects, the terminal identities and the lower bound involving the larger of the two gains. `theoremB_exact` needs local dimension identities on both spaces to add the forward and backward gains.

## Center graphs

[CenterJoint](CenterJoint.lean) uses the same lifted probability throughout. It obtains strict Hausdorff gain from [the endpoint argument](../pesin/PesinBridge/DCenter.lean), transfers the two base entropies to the graph, and applies the factor comparison to the second forward level. [CenterFromFlag](CenterFromFlag.lean) applies `finite_flag` in both time directions. The resulting entropy and conditional dimension identities give the formula in [CenterEntropy](CenterEntropy.lean).

For $h$ the first forward partial entropy, the conclusions include

$$
c\le h<a,\qquad
D=3+\left(\frac{1}{a-c}-\frac1a\right)(a-h),\qquad
3<D\le3+\frac ca.
$$

The lifted measure is exact dimensional of dimension $D$. Equality in the upper bound holds precisely when $h=c$, equivalently when the second forward dimension increment is one. This concerns the lifted measure. It does not identify the Hausdorff dimension of the entire graph.

## Hypotheses still needed

* The [endpoint geometry](../pesin/TheoremD.zh.md), including the typical center patch, orbitwise fiber charts and control of slope errors along strong arcs.
* Geometric flags. Their labels are increasing, separate points by future names modulo null sets and have a finite-observation past at the terminal level. At adjacent levels one needs two relative mass comparisons between balls and cylinders, with subexponential errors. See [Geometry](https://github.com/jiesongzhang/lean4-ledrappier-young/blob/7e739815c8ce878f4c448c3c579556e58e63056e/GeometricBound.lean).
* For the exact center formula, the base KS entropies, a fast base observation of entropy $a$, local projection and constancy of labels, nesting, two multiplicity bounds, injectivity at the fastest inverse level on a conull set, and the local product dimension identity.

## Reproduction

Use Lean 4.36.0 on Linux. Build the [Pesin extension](../pesin/README.md#build-and-verification) with its compact import configuration. From the repository root, run the following commands. The check uses temporary object files and leaves all three source trees unchanged.

```sh
git clone https://github.com/jiesongzhang/lean4-ledrappier-young.git .lake/ly-check
git -C .lake/ly-check checkout --detach 7e739815c8ce878f4c448c3c579556e58e63056e
git clone https://github.com/marcmorningstar/lean4-ergodic-theory.git .lake/et-check
git -C .lake/et-check checkout --detach ae16fa3851e3ff46b64d05e3a2639662ece39863
cd extensions/pesin
lake --packages=.lake/compact.json build Mathlib.Analysis.PSeries Mathlib.MeasureTheory.Function.Floor
lake --packages=.lake/compact.json env python3 ../ly-graphs/check.py ../../.lake/ly-check ../../.lake/et-check
```

The [check script](check.py) verifies [the selected external source files](sources.txt) and builds the required modules. Castro's project already includes part of ErgodicTheory. The script combines existing objects with the additional entropy and dimension modules in a temporary search path, avoiding a second copy of the existing modules. Set the environment variable JOBS to limit compilation and replay concurrency. It defaults to three.

The [joint audit](test/Axioms.lean) imports the Pesin extension and both applications together. It checks the dependency axioms of the named theorems and every declaration from the ten application modules. The verification log records the local build and module replay. It does not represent a full replay of Mathlib or GitHub Actions coverage of these optional extensions.

This extension adapts material from the original JZM 2612.0001 Lean project and was developed with OpenAI Codex. The external repositories retain their own licenses.
