import TheoremBBridge.VerticalPropagation
import TheoremBBridge.VerticalNatural

/-!
# Automatic backward contraction of adapted disks

At almost every center a single positive cut and one tube radius
work for every adapted disk after restriction of its domain.
-/

open MeasureTheory Manifold Bundle Filter Module Set
open SmoothDynamics.Frame SmoothDynamics.GrowthTransport
open scoped Topology Manifold

namespace LedrappierYoung.Vertical

noncomputable section

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "TX(" d "," N ")" => (fun z : N => TangentSpace I(d) z)


open scoped ContDiff MeasureTheory
open RenormalisationCLT.Pesin InvariantGraphs LedrappierYoung.StrongArc

local notation "A" => 𝓘(ℝ, ℝ × ℝ)

namespace DiskContraction

variable {M : Type} [MetricSpace M] [ChartedSpace E(3) M] [IsManifold I(3) ∞ M]
    [RiemannianBundle TX(3,M)]
    {C U : ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}
    [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [IsRiemannianManifold I(3) M]
    [IsContMDiffRiemannianBundle I(3) ∞ E(3) TX(3,M)]
    {μ : Measure M} [IsProbabilityMeasure μ] {α : ℝ}
    {f : C1PlusHolderDiffeo I(3) M α}

set_option maxHeartbeats 1300000 in
theorem ae_contract (he : Ergodic f μ) (hC : InvariantTangentLine 3 f C)
    (hU : InvariantTangentLine 3 f U) (hdom : ∀ x, lineExpansion 3 f C x ≤ lineExpansion 3 f U x)
    (hc : 0 < lineExponent 3 μ f C) :
    ∃ δ > (0 : ℝ), ∀ᵐ x ∂μ, ∀ g : ℝ × ℝ → M, g 0 = x → ContMDiffAt A I(3) 1 g 0 →
      ∀ K ≥ (0 : ℝ), (∀ᶠ p in 𝓝 (0 : ℝ × ℝ), AdaptedAt g C U K p) →
        ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), g p ∈ Tube f.toHomeomorph.toEquiv
          (lineExponent 3 μ f C / 4) δ x := by
  obtain ⟨q,hq,hq'⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(3) ∞ E(3) TX(3,M)).exists_contMDiff
  let : IsContinuousRiemannianBundle E(3) TX(3,M) := ⟨q,hq.continuous,hq'⟩
  have hpos := hC.expansion_pos (T := f.toHomeomorph.toEquiv) f.holder.1 f.holder_symm.1
  have hcont := hC.continuous_expansion f.holder.1
  have hr := ae_pastProduct_rate f.toHomeomorph.toMeasurableEquiv he hpos (hC.log_integrable f)
  obtain ⟨δ,hδ,hd⟩ := product_bound (T := f.toHomeomorph.toEquiv)
    f.toHomeomorph.symm.continuous hpos hc hcont
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hr] with x hx g hg hs K hK h
  subst x
  obtain ⟨k,hk⟩ := mem_centerBlock_of_rate hpos hc hx
  exact contract (T := f.toHomeomorph.toEquiv) hC hU f.holder.1 f.holder_symm.1
    hdom hs hK h hc hδ (hd k _ hk)

end DiskContraction
end
end LedrappierYoung.Vertical
