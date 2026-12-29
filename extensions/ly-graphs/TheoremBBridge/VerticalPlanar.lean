import TheoremBBridge.VerticalLocal
import TheoremBBridge.VerticalImmersion

/-!
# A single immersed disk with backward contraction

Each selected center can use a different disk, radius and positive
rate of backward convergence. Choosing from countably many cuts
gives a common threshold below the center exponent.
-/

open MeasureTheory Manifold Bundle Filter Module Set
open SmoothDynamics.Frame SmoothDynamics.GrowthTransport
open scoped Topology Manifold

namespace LedrappierYoung.Vertical

noncomputable section

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "TX(" d "," N ")" => (fun z : N => TangentSpace I(d) z)


open scoped ContDiff MeasureTheory NNReal
open RenormalisationCLT.Pesin InvariantGraphs LedrappierYoung.StrongArc

local notation "A" => 𝓘(ℝ, ℝ × ℝ)

variable {M V : Type} [MetricSpace M] [ChartedSpace E(3) M] [MeasurableSpace M]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {μ : Measure M} {arc : M → ℝ → M} {v : M → ℝ} {T : M ≃ M}

/-- The geometric data at one center for one (nonuniform) contraction rate. -/
structure PlanarDisk.At (P : CenterLift T v V) (B : PlanarDisk P arc) (x : M) (b : ℝ) : Prop where
  origin : B.chart 0 = x
  measurable : Measurable B.chart
  smooth : ContMDiffAt A I(3) 1 B.chart 0
  immersion : Function.Injective (mfderiv A I(3) B.chart 0)
  contracted : ∃ R : ℝ, ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), B.chart p ∈ Tube T b R x

/-- No fixed cut or uniform constant over the set of centers is needed. -/
def HasPlanarDisks (μ : Measure M) (P : CenterLift T v V) (arc : M → ℝ → M) : Prop :=
  ∃ᶠ x in ae μ, ∃ B : PlanarDisk P arc, ∃ b > (0 : ℝ), PlanarDisk.At P B x b

private theorem HasPlanarDisks.select {P : CenterLift T v V} (h : HasPlanarDisks μ P arc)
    {c : ℝ} (hc : 0 < c) :
    ∃ t > (0:ℝ), t < c ∧ ∃ᶠ x in ae μ, ∃ B : PlanarDisk P arc,
      ∃ b > t, PlanarDisk.At P B x b := by
  by_contra hbad
  have hfull : ∀ᵐ x ∂μ, ∀ q : ℚ, 0 < (q : ℝ) → (q : ℝ) < c →
      ¬ ∃ B : PlanarDisk P arc, ∃ b > (q : ℝ), PlanarDisk.At P B x b := by
    apply ae_all_iff.mpr
    intro q
    by_cases hq : 0 < (q : ℝ) ∧ (q : ℝ) < c
    · have hn : ¬ ∃ᶠ x in ae μ, ∃ B : PlanarDisk P arc,
          ∃ b > (q : ℝ), PlanarDisk.At P B x b := fun hf => hbad ⟨q,hq.1,hq.2,hf⟩
      exact (not_frequently.mp hn).mono fun _ hx _ _ => hx
    exact .of_forall fun _ h₁ h₂ => (hq ⟨h₁,h₂⟩).elim
  obtain ⟨x,⟨B,b,hb,hB⟩,hx⟩ := ((show ∃ᶠ x in ae μ, ∃ B : PlanarDisk P arc,
    ∃ b > (0 : ℝ), PlanarDisk.At P B x b from h).and_eventually hfull).exists
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (lt_min hc hb)
  exact hx q hq (lt_min_iff.mp hq').1 ⟨B,b,(lt_min_iff.mp hq').2,hB⟩

variable [IsManifold I(3) ∞ M] [BorelSpace M] [CompactSpace M]
    [RiemannianBundle TX(3,M)] [IsContMDiffRiemannianBundle I(3) ∞ E(3) TX(3,M)]
    [ConnectedSpace M] [IsRiemannianManifold I(3) M] [IsProbabilityMeasure μ]
    {C U : ∀ x : M, Submodule ℝ (TangentSpace I(3) x)} {α : ℝ}

set_option maxHeartbeats 1400000 in
theorem planar_patches
    (f : C1PlusHolderDiffeo I(3) M α) (he : Ergodic f μ)
    (hv : μ ≪ (μH[(3 : ℝ)] : Measure M))
    (hU : InvariantTangentLine 3 f U) (hC : InvariantTangentLine 3 f C)
    (hc : 0 < lineExponent 3 μ f C) (ha : 2 * lineExponent 3 μ f C < lineExponent 3 μ f U)
    {P : CenterLift f.toHomeomorph.toEquiv (lineExpansion 3 f C) V}
    (h : HasPlanarDisks μ P arc) :
    HasLocalPatches μ f.toHomeomorph.toEquiv arc P.observation (lineExpansion 3 f C)
      (lineExponent 3 μ f C) V := by
  obtain ⟨t, ht, htc, hsel⟩ := h.select hc
  have hb := (center_base_of_lines f he hv hU hC hc (by linarith)).1
  have hcut := (ae_center_disk f he hv hc ha ht htc hb).1
  have hi := ae_tube_in_leafBall f he ht htc hcut
  obtain ⟨g,hg,hg'⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(3) ∞ E(3) TX(3,M)).exists_contMDiff
  let : IsContinuousRiemannianBundle E(3) TX(3,M) := ⟨g,hg.continuous,hg'⟩
  refine P.local_patches ht htc ((hsel.and_eventually hi).mono ?_)
  rintro x ⟨⟨B,b,htb,hB⟩,hx⟩
  refine ⟨B,hB.measurable,chart_inverse_bound hB.smooth hB.immersion,?_⟩
  intro r hr
  obtain ⟨R,hR,hle⟩ := hx r hr
  obtain ⟨K,hK⟩ := hB.contracted
  have hlim : Tendsto B.chart (𝓝 0) (𝓝 x) := hB.origin ▸ hB.smooth.continuousAt
  exact (tube_germ f.toHomeomorph.symm.continuous hlim htb hR hK).mono fun _ hp => hle hp

end
end LedrappierYoung.Vertical
