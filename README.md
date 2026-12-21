# Smooth dynamics in Lean 4

This library collects lemmas for smooth dynamics that can be used independently of any
one paper. It uses Lean 4.36.0 and mathlib v4.36.0. The only direct package dependency is
mathlib. [中文说明](README.zh.md)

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
fibers and comparisons of negative rates. The audit checks declarations by source module,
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

## Results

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

## Scope and contributions

The fast sets are defined metrically. Identifying them with Pesin manifolds requires a
geometric theorem. The splitting lemmas use specified growth data at a regular point.
The volume estimates require coordinate control. The development does not establish
the Pesin manifold theorem, the Ledrappier–Young formula or an entropy rigidity criterion.

Small self-contained contributions are welcome. Check for an existing result in mathlib,
state the remaining hypotheses explicitly, and include an example when adding an interface.
Keep the umbrella import and the module audit up to date. Run all four commands above before
opening a pull request.

The initial Lean implementation and tests were developed with OpenAI Codex. The build
and axiom checks are reproducible. Independent mathematical review of the statements is welcome.

## License

Apache-2.0. See [LICENSE](LICENSE).
