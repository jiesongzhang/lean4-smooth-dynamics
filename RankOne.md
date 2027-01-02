# Rank-one factors and global rigidity of Anosov actions

[Manuscript v2](https://jiesongzhang.github.io/jzm/2701.0001v2/) · [Module index](Index.md) · [Examples](test/Examples.lean)

**Partial formalization.** The regularity argument in §3.5 is proved in finite-dimensional coordinates. Theorems A and B still require geometric input beyond the hypotheses of the paper. The principal gaps are the original leaf parametrizations, the uniform comparison estimates for neutral plaques and the spanning property for the marked wall charts.

```lean
import SmoothDynamics.RankOne
open SmoothDynamics.RankOne

#check Coarse.Original.anosov_iff_of_weights
#check contDiffAt_of_plaques
#check HomogeneousSpace.exists_power_smooth_of_estimates
#check relative_rigidity
#check HyperbolicCharts.smooth_stability
#check FrameFamily.smooth_limit
#check VerticalData.hyperbolic_deformation
```

The sections refer to v2. The acting group is written multiplicatively in Lean.

## Theorem A

**Anosov elements (§2).** [IsAnosov.expansive](SmoothDynamics/RankOne/AnosovExpansive.lean) proves expansivity on a compact smooth manifold without boundary, directly from the tangent splitting. [Coarse.Original.chamber_criterion](SmoothDynamics/RankOne/CoarseCriterion.lean) relates the Anosov property, expansivity, hyperbolicity of the model and nonvanishing of the coarse weights. `Coarse.Original.anosov_iff_model` specializes the criterion to a marked lattice quotient.

The [endpoint induction](SmoothDynamics/RankOne/CoarseFlag.lean) constructs successive retractions and complementary tangent projections from the original immersed leaf coordinates. [Coarse.Original.anosov_iff_of_weights](SmoothDynamics/RankOne/CoarseWeightCriterion.lean) specializes this argument to an action of the integer lattice. Expansivity makes each fixed-period set finite. [Rounding in the stabilizer](SmoothDynamics/RankOne/CoarseStabilizer.lean) produces wall elements at every periodic center. The [weight estimates](SmoothDynamics/RankOne/CoarseWeights.lean) yield polynomial bounds in both directions on the endpoint and exponential decay on the tail.

Inputs still include global parameters on the full summands, bi-Hölder markings, dense periodic centers and an expansive contracting element on each summand with a smooth ambient inverse extension. The [linear data](SmoothDynamics/RankOne/CoarseLattice.lean) include an ordered splitting, proportional weights within each block, polynomial growth bounds after factoring out the weights, and the identification of the tested weights with model eigenvalue moduli. Obtaining these data from the hypotheses of Theorem A remains open.

**Retractions and changes of origin (§§2–3, 5).** [exists_periodic_leaf_model](SmoothDynamics/RankOne/PeriodicLeaf.lean) constructs the finite-jet embedding of a globally attracting return in Euclidean coordinates with contracting derivative at the origin. The cutoff is the first omitted degree. [smooth_wall_on_manifold](SmoothDynamics/RankOne/ManifoldReturn.lean) uses the spectral bound on a parametrized stable leaf, the local Hölder bound and the model wall estimates. [neutral_quotient_chart](SmoothDynamics/RankOne/NeutralQuotient.lean) constructs a transverse coordinate on a reference plaque given the subgroup translations, spatial derivative bounds and a local section. The extension across a full preimage is treated below.

[polynomial_extension_of_factorization](SmoothDynamics/RankOne/CosetRescaling.lean) rescales a moving coset, interpolates a family of observations with different return times, and extends the return laws to real time. The proof assumes the transverse polynomial factorization, the description of the subgroup by admissible curves, degree bounds on cosets and the translation property. Deriving these inputs for periodic leaves remains open in this development.

**Spanning plaques (§3.5).** [contDiffAt_of_plaques](SmoothDynamics/RankOne/SpanningPlaques.lean) proves smoothness at a point from continuity, spanning tangent spaces and uniform plaque estimates. The plaques may have different dimensions. The assumptions include Hölder control of tangent projections and uniformly bounded lifts. The [interior estimates](SmoothDynamics/RankOne/InteriorEstimates.lean) allow both the maps and the frames to vary. A common neighborhood works for every order. The proof combines [interpolation in a frozen frame](SmoothDynamics/RankOne/FrameInterpolation.lean) with [polynomial approximation at all scales](SmoothDynamics/RankOne/Campanato.lean).

**Maximal quotients (§4).** [HomogeneousSpace.exists_power_factor](SmoothDynamics/RankOne/Checks.lean) gives one finite-index restriction that works for every subgroup. It identifies the fibers of the displacement quotient with the smallest closed equivalence relation containing the subaction orbits and proves path connectedness of the fibers. The argument works in arbitrary nilpotency class with a global exponential chart, the stated exponential identities and equivariant linear action. It derives the spanning and discreteness estimates. In the two-step case, `HomogeneousSpace.exists_power_maximal` derives the identities and linearity from the group law and continuity.

**Smooth quotient (§§3.6, 4).** [HomogeneousSpace.exists_power_smooth_of_estimates](SmoothDynamics/RankOne/StrongQuotient.lean) uses the same power subgroup for all subactions. For each subaction, assume a neutral subgroup spanning together with the kernel, smooth logarithmic multiplication and [NeutralEstimates](SmoothDynamics/RankOne/HomogeneousBoxes.lean). The proof constructs the product boxes and the transverse atlas, proves that the marked projection is a submersion and obtains the unique smooth quotient action. In class at most two the product law supplies smooth logarithmic multiplication. [NeutralEstimates.of_pairs](SmoothDynamics/RankOne/ReferencePairs.lean) reduces the regularity conditions to estimates on marked pairs with linear plaque coordinates and the stated spanning tests.

[MetricQuotient](SmoothDynamics/RankOne/MetricQuotient.lean) gives continuous descent and finite-index invariance. [IsMaximalFactor.unique_smooth_base](SmoothDynamics/RankOne/QuotientAtlas.lean) gives uniqueness up to a unique diffeomorphism.

## Theorem B

**Comparison (§6.1).** [relative_rigidity](SmoothDynamics/RankOne/RelativeRigidity.lean) proves that the prescribed homeomorphism is a diffeomorphism exactly when all its prescribed base maps are diffeomorphisms. The hypotheses include surjective submersions, the commuting diagrams, a wall model, the fixed-space condition and spanning wall charts in both directions. The argument derives nondegeneracy of the vertical returns, uses [fixed sections](SmoothDynamics/RankOne/PlaqueComparison.lean) on plaques and applies the spanning lemma. [WallRelation.in_comparison_charts](SmoothDynamics/RankOne/MarkedWallCharts.lean) constructs the chart relations from marked plaque data.

**Stability (§6.2).** [HyperbolicCharts.conjugate_near](SmoothDynamics/RankOne/HyperbolicCharts.lean) constructs small conjugacies by solving the stable and unstable equations on continuous sections. [TranslationPerturbation.of_twoStep](SmoothDynamics/RankOne/ClassTwoStability.lean) supplies the product law in adapted exponential coordinates for a class-two model. [HyperbolicCharts.smooth_stability](SmoothDynamics/RankOne/RelativeStability.lean) extends the conjugacy to the action and proves smoothness when the projected dynamics agree. This uses adapted charts, expansive base dynamics and the two wall transport hypotheses for projection-preserving conjugacies.

**Deformations (§6.3–4).** [VerticalCenter](SmoothDynamics/RankOne/VerticalCenter.lean) extracts an abelian invariant direction from the failure of the fixed-vector condition. [VerticalData.hyperbolic_deformation](SmoothDynamics/RankOne/HyperbolicDeformation.lean) constructs a continuous nonsmooth transfer and a smooth family preserving the given finite measure and every quotient invariant under the vertical translations. Every open parameter interval contains continuum many actions inequivalent even after connected finite covers and finite-index restrictions. The inputs include normalized locally free translations, an expansive element with a fixed point, invariant measure and a hyperbolic torus quotient in lattice coordinates. Realizing these data on the nilmanifold and proving persistence of the Anosov property remain separate.

## Further results

* **§7.3.** [smooth_of_tensor_square](SmoothDynamics/RankOne/TensorObstruction.lean) proves regularity from the two-copy tensor identity by a diagonal Fourier estimate. [TwoCopyIdentity.both_smooth](SmoothDynamics/RankOne/TwoCopies.lean) also proves regularity of the inverse, given a Jacobian equation with Lipschitz potential, local product bounds and dense periodic points. The particular nilmanifold construction and the sharp dimension bound in §7.2 are outside this proof.
* **§8.** [IsMaximalFactor.same_fibers](SmoothDynamics/RankOne/Perturbation.lean) shows that conjugacies carry maximal fibers to maximal fibers. [FrameFamily.smooth_limit](SmoothDynamics/RankOne/SequenceConvergence.lean) upgrades uniform convergence on an open chart to smooth convergence on every compact subset under uniform spanning-curve estimates. It needs no frame for the limit. [FrameFamily.smooth_convergence](SmoothDynamics/RankOne/FrameConvergence.lean) treats compact parameter spaces. Constructing compatible charts on the varying bases and the simultaneous near-identity diffeomorphisms remains open.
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
