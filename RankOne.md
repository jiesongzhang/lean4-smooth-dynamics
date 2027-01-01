# Rank-one factors and global rigidity of Anosov actions

[Manuscript v2](https://jiesongzhang.github.io/jzm/2701.0001v2/) · [Module index](Index.md) · [Examples](test/Examples.lean)

**Partial formalization.** Several arguments below are theorems in their own right. The Lean development does not yet prove Theorems A and B from the hypotheses of the paper. The most substantial remaining step is to construct uniform coarse and neutral plaque coordinates for an arbitrary marked realization.

```lean
import SmoothDynamics.RankOne
open SmoothDynamics.RankOne

#check HomogeneousSpace.exists_power_factor
#check PlaqueAtlas.chamber_criterion
#check VerticalData.hyperbolic_deformation
```

The sections refer to v2. The acting group is written multiplicatively in Lean.

## Theorem A

**Anosov elements (§2).** [IsAnosov.expansive](SmoothDynamics/RankOne/AnosovExpansive.lean) proves expansivity on a compact smooth manifold without boundary, directly from the hyperbolic splitting on the tangent bundle. [IsAnosov.lattice_model](SmoothDynamics/RankOne/MarkedModel.lean) rules out unit-modulus eigenvalues of the marked linear model. For the converse, [PlaqueAtlas.chamber_criterion](SmoothDynamics/RankOne/Chambers.lean) proves the equivalence of the Anosov property, expansivity, model hyperbolicity and nonvanishing of the coarse weights. It takes invariant transverse plaques and contracting model coordinates on the signed rays as inputs.

**Retractions and changes of origin (§§2–3, 5).** [exists_periodic_leaf_model](SmoothDynamics/RankOne/PeriodicLeaf.lean) constructs the finite-jet embedding of a globally attracting return in Euclidean coordinates with contracting derivative at the origin. The cutoff is the first omitted degree. [smooth_wall_on_manifold](SmoothDynamics/RankOne/ManifoldReturn.lean) uses the spectral bound on a parametrized stable leaf, the local Hölder bound and the model wall estimates. [neutral_quotient_chart](SmoothDynamics/RankOne/NeutralQuotient.lean) constructs a transverse coordinate on a reference plaque given the subgroup translations, spatial derivative bounds and a local section. The extension of these submersion coordinates from a reference plaque to the entire preimage of a base chart remains to be proved.

[polynomial_extension_of_factorization](SmoothDynamics/RankOne/CosetRescaling.lean) rescales a moving coset, interpolates a family of observations with different return times, and extends the return laws to real time. The proof assumes the transverse polynomial factorization, the description of the subgroup by admissible curves, degree bounds on cosets and the translation property. Deriving these inputs for periodic leaves remains open in this development.

**Maximal quotients (§4).** [HomogeneousSpace.exists_power_factor](SmoothDynamics/RankOne/Checks.lean) gives one finite-index restriction that works for every subgroup. It identifies the fibers of the displacement quotient with the smallest closed equivalence relation containing the subaction orbits and proves path connectedness of the fibers. The argument works in arbitrary nilpotency class with a global exponential chart, the stated exponential identities and equivariant linear action. It derives the spanning and discreteness estimates. In the two-step case, `HomogeneousSpace.exists_power_maximal` derives the identities and linearity from the group law and continuity.

[MetricQuotient](SmoothDynamics/RankOne/MetricQuotient.lean) gives continuous descent and finite-index invariance. [IsMaximalFactor.smooth_base](SmoothDynamics/RankOne/QuotientAtlas.lean) starts with a topological maximal quotient. Given transverse charts whose pullbacks are submersions with a common complement on their whole preimages, it proves smooth compatibility of the charts and constructs a smooth quotient action. `IsMaximalFactor.smooth_factor` and `IsMaximalFactor.unique_smooth_base` give smooth descent and uniqueness up to a unique diffeomorphism, including after finite-index restriction.

## Theorem B

**Comparison (§6.1–2).** [PlaqueComparison.smooth_iff](SmoothDynamics/RankOne/PlaqueComparison.lean) constructs the local product formula via a section of fixed points. For nondegenerate vertical returns and a comparison respecting both the translations and the returns, smoothness of the local comparison is equivalent to smoothness of its base map. The global passage from plaque estimates to smoothness remains open here. [relative_stability_radius](SmoothDynamics/RankOne/Perturbation.lean) starts from a small conjugacy for one element.

**Deformations (§6.3–4).** [VerticalCenter](SmoothDynamics/RankOne/VerticalCenter.lean) extracts an abelian invariant direction from the failure of the fixed-vector condition. [VerticalData.hyperbolic_deformation](SmoothDynamics/RankOne/HyperbolicDeformation.lean) constructs a continuous nonsmooth transfer and a smooth family preserving the given finite measure and every quotient invariant under the vertical translations. Every open parameter interval contains continuum many actions inequivalent even after connected finite covers and finite-index restrictions. The inputs include normalized locally free translations, an expansive element with a fixed point, invariant measure and a hyperbolic torus quotient in lattice coordinates. Realizing these data on the nilmanifold and proving persistence of the Anosov property remain separate.

## Further results

* **§7.3.** [smooth_of_tensor_square](SmoothDynamics/RankOne/TensorObstruction.lean) proves regularity from the two-copy tensor identity by a diagonal Fourier estimate. [TwoCopyIdentity.both_smooth](SmoothDynamics/RankOne/TwoCopies.lean) also proves regularity of the inverse, given a Jacobian equation with Lipschitz potential, local product bounds and dense periodic points. The particular nilmanifold construction and the sharp dimension bound in §7.2 are outside this proof.
* **§8.** [IsMaximalFactor.same_fibers](SmoothDynamics/RankOne/Perturbation.lean) shows that conjugacies carry maximal fibers to maximal fibers. Smooth convergence of projections remains open here.
* **§9.2.** [projection_derivative_gap](SmoothDynamics/RankOne/ProjectionGap.lean) proves the lower bound of one third for the vertical derivative error of any equivariant projection, given the dense orbit, fixed slice and two local forms of the conjugacy. The construction of the sequence of torus perturbations is a separate step.

## Verification

Use Lean 4.36.0 and the pinned mathlib dependency. Run these commands in the project root.

```bash
lake exe cache get
lake build
lake env lean -DwarningAsError=true test/Examples.lean
lake env lean -DwarningAsError=true test/Axioms.lean
bash test/replay.sh
```

The [axiom audit](test/Axioms.lean) checks declarations of the core library, including private and generated constants. It allows only `propext`, `Classical.choice` and `Quot.sound`. The [replay script](test/replay.sh) runs the Lean kernel check in a fresh process for each module. For the two names that also denote entire subtrees it invokes `LeanChecker`’s `replayFromImports` directly so that only the named module is replayed. These checks verify the formal statements under their explicit hypotheses. The correspondence with the manuscript requires a separate mathematical review.
