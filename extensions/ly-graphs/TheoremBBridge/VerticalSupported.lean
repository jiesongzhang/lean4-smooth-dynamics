import TheoremBBridge.VerticalPatch
import PesinBridge.DBase

/-!
# Local geometry suffices on a positive set of centers

Choose a cut below the center exponent. Arbitrarily small patches are
needed only along a sequence of radii, and the set of centers does not
have to be measurable. The proof constructs the common backward block
and all of the measure data of the center patch.
-/

open MeasureTheory Manifold Bundle Filter Module Set
open SmoothDynamics.Frame SmoothDynamics.GrowthTransport
open scoped Topology Manifold

namespace LedrappierYoung.Vertical

noncomputable section

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "TX(" d "," N ")" => (fun z : N => TangentSpace I(d) z)


open scoped ContDiff MeasureTheory ENNReal NNReal
open RenormalisationCLT.Pesin InvariantGraphs SmoothDynamics.Pesin
open SmoothDynamics.ConditionalPlaques SmoothDynamics.ConditionalTower
open LedrappierYoung.StrongArc


open InvariantGraphs.CenterArc

variable {Y Z : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MetricSpace Z]

/-- A patch exists in arbitrarily small intrinsic center-unstable balls
at a set of centers that cannot be excluded by a null set. -/
def HasLocalPatches {X : Type} [MetricSpace X] [MeasurableSpace X] (μ : Measure X)
    (f : X ≃ X) (arc : X → ℝ → X) (line : X → Z) (v : X → ℝ) (c : ℝ)
    (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] : Prop :=
  ∃ t : ℝ, 0 < t ∧ t < c ∧ ∃ᶠ x in ae μ, ∃ᶠ r in 𝓝[>] (0 : ℝ),
    Nonempty (LocalPatch f arc line v (leafBall f t r x) Y)

variable {M : Type} [MetricSpace M] [ChartedSpace E(3) M] [IsManifold I(3) ∞ M]
    [RiemannianBundle TX(3,M)] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    [IsContMDiffRiemannianBundle I(3) ∞ E(3) TX(3,M)]
    [ConnectedSpace M] [IsRiemannianManifold I(3) M]
    {μ : Measure M} [IsProbabilityMeasure μ] {α a c t : ℝ}
variable {C U : ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}
    {arc : M → ℝ → M} {line : M → Z}

set_option maxHeartbeats 1900000 in
theorem supported_patch
    (f : C1PlusHolderDiffeo I(3) M α) (he : Ergodic f μ)
    (hv : μ ≪ (μH[(3 : ℝ)] : Measure M))
    (hU : InvariantTangentLine 3 f U) (hC : InvariantTangentLine 3 f C)
    (hc : 0 < lineExponent 3 μ f C) (ha : 2 * lineExponent 3 μ f C < lineExponent 3 μ f U)
    (hpatch : HasLocalPatches μ f.toHomeomorph.toEquiv arc line (lineExpansion 3 f C)
      (lineExponent 3 μ f C) Y) :
    ∃ G : Set M, MeasurableSet G ∧
      Nonempty (BackwardBlock f.toHomeomorph.toEquiv (lineExpansion 3 f C) G) ∧
      Nonempty (CenterArc.Patch μ f.toHomeomorph.toEquiv arc line G Y) := by
  obtain ⟨t, ht, htc, hlocal⟩ := hpatch
  let v := lineExpansion 3 f C
  have hp : ∀ x, 0 < v x :=
    hC.expansion_pos (T := f.toHomeomorph.toEquiv) f.holder.1 f.holder_symm.1
  have hS : ∀ᵐ x ∂μ, x ∈ positiveSet f v := by
    have hr := DOscillation.ae_rate_product (J := jac f v) he (.of_forall hp)
      (hC.log_integrable f) (.of_forall fun x n => by
        apply Finset.prod_congr rfl
        exact fun i _ => abs_of_pos (hp _))
    exact hr.mono fun _ hx => ⟨_, hc, hx.hasRate⟩
  have hdata := ae_patch_data f he hv hU hC hc ha ht htc hS
  have hb := (center_base_of_lines f he hv hU hC hc (by linarith)).1
  have hcut := (ae_center_disk f he hv hc ha ht htc hb).1
  have hinc := ae_leafBall_in_tube f μ he ht htc hcut
  obtain ⟨x, hx, ⟨G, hG, hB, R, hR, hsup, hnull⟩, K, hK, hsub⟩ :=
    (hlocal.and_eventually (hdata.and hinc)).exists
  obtain ⟨r, ⟨B⟩, hball, hr⟩ :=
    (hx.and_eventually (hsub.and (Ioo_mem_nhdsGT (div_pos hR hK)))).exists
  have hle : K * r ≤ R := (mul_comm _ _).trans_le ((lt_div_iff₀ hK).mp hr.2).le
  have hi : leafBall f.toHomeomorph.toEquiv t r x ⊆ Tube f.toHomeomorph.toEquiv t R x :=
    fun y hy i => (hball hy i).trans (mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le)
  exact ⟨G, hG, hB, ⟨B.patch (measure_mono_null (sdiff_subset_sdiff_left hi) hnull)
    (hi.trans hsup)⟩⟩

end
end LedrappierYoung.Vertical
