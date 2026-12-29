import TheoremBBridge.VerticalDisk

/-!
# Transferring an ambient full set to a center-unstable patch

At the cut below the center exponent, equivalence of the fast
conditionals and Hausdorff volume transfers any fixed full-measure
property to a small tube. The same tube lies in the support of a
single uniform backward center block.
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


section Transfer

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {x : X} {f : X ≃ X} {t : ℝ} {d : ℕ} {A S : Set X} {ρ : Measure X}

private theorem local_two
    (hfin : ∃ R > (0 : ℝ), (μH[2] : Measure X) (Tube f t R x) ≠ ⊤)
    (hin : ∃ r > (0 : ℝ), Tube f t r x ⊆ A)
    (hk : ρ = (μH[(d : ℝ)] : Measure X).restrict A)
    (hs : TubeSupport f t x ρ) (hS : ∀ᵐ y ∂ρ, y ∈ S) :
    ∃ r > (0 : ℝ), (μH[2] : Measure X) (Tube f t r x \ S) = 0 := by
  obtain ⟨R, hR, hf⟩ := hfin
  obtain ⟨r, hr, hh⟩ := hs R hR
  have hx : x ∈ Tube f t r x := fun n => by
    rw [dist_self]
    exact mul_nonneg hr.le (Real.exp_pos _).le
  have hp : 0 < (μH[(d : ℝ)] : Measure X) (Tube f t R x) := by
    have hpos := hh x hx 1 zero_lt_one
    rw [hk] at hpos
    exact hpos.trans_le ((Measure.restrict_le_self _).trans (measure_mono inter_subset_right))
  have hd : (d : ℝ) ≤ 2 := by
    by_contra! h
    exact hp.ne' ((Measure.hausdorffMeasure_zero_or_top h _).resolve_right hf)
  obtain ⟨b, hb, hsub⟩ := hin
  refine ⟨b, hb, le_bot_iff.mp ((Measure.hausdorffMeasure_mono hd _).trans ?_)⟩
  rw [hk] at hS
  exact ((measure_mono (show Tube f t b x \ S ⊆ {y | y ∉ S} ∩ A from
    fun _ h => ⟨h.2, hsub h.1⟩)).trans (Measure.le_restrict_apply _ _)).trans_eq (ae_iff.mp hS)

end Transfer

variable {M : Type} [MetricSpace M] [ChartedSpace E(3) M] [IsManifold I(3) ∞ M]
    [RiemannianBundle TX(3,M)] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    [IsContMDiffRiemannianBundle I(3) ∞ E(3) TX(3,M)]
    [ConnectedSpace M] [IsRiemannianManifold I(3) M]
    {μ : Measure M} [IsProbabilityMeasure μ] {α a c t : ℝ}
variable {C U : ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}

set_option maxHeartbeats 1600000 in
theorem ae_patch_data {S : Set M}
    (f : C1PlusHolderDiffeo I(3) M α) (he : Ergodic f μ)
    (hv : μ ≪ (μH[(3 : ℝ)] : Measure M))
    (hU : InvariantTangentLine 3 f U) (hC : InvariantTangentLine 3 f C)
    (hc : 0 < lineExponent 3 μ f C) (ha : 2 * lineExponent 3 μ f C < lineExponent 3 μ f U)
    (ht : 0 < t) (htc : t < lineExponent 3 μ f C) (hS : ∀ᵐ x ∂μ, x ∈ S) :
    ∀ᵐ x ∂μ, ∃ G : Set M, MeasurableSet G ∧
      Nonempty (BackwardBlock f.toHomeomorph.toEquiv (lineExpansion 3 f C) G) ∧
      ∃ r > (0 : ℝ), Tube f.toHomeomorph.toEquiv t r x ⊆ (μ.restrict G).support ∧
        (μH[2] : Measure M) (Tube f.toHomeomorph.toEquiv t r x \ S) = 0 := by
  obtain ⟨g,hg,hg'⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(3) ∞ E(3) TX(3,M)).exists_contMDiff
  let : IsContinuousRiemannianBundle E(3) TX(3,M) := ⟨g,hg.continuous,hg'⟩
  have hb := (center_base_of_lines f he hv hU hC hc (by linarith)).1
  obtain ⟨hcut, hdisk⟩ := ae_center_disk f he hv hc ha ht htc hb
  obtain ⟨du,_,_,_,_,P,K,_,p,_,_,_,_,hk,_,hs,_,hac,_⟩ :=
    fast_entropy_of_spectrum f μ he ht htc hcut hv
  have hs' : ∀ᵐ x ∂μ, TubeSupport f.toHomeomorph.toEquiv t x (law μ P.index x) := by
    filter_upwards [hs,hac] with x hx hx' R hR
    obtain ⟨r,hr,hpos⟩ := hx R hR
    exact ⟨r,hr,fun y hy ε hε => hx'.pos_mono (hpos y hy ε hε)⟩
  have hpos := hC.expansion_pos (T := f.toHomeomorph.toEquiv) f.holder.1 f.holder_symm.1
  have hcont := hC.continuous_expansion f.holder.1
  have hr := ae_pastProduct_rate f.toHomeomorph.toMeasurableEquiv he hpos (hC.log_integrable f)
  have hblock := ae_supported_block f.toHomeomorph hpos hcont hc ht.le
    (hr.mono fun _ hx => mem_centerBlock_of_rate hpos hc hx) P.measurable_index hs'
  filter_upwards [hblock,hdisk,p.inner,hk,hs,hac,
    ae_ae_condExpKernel P.measurable_index.comap_le hS] with x hx hd hi heq hsx hacx hfull
  obtain ⟨L,hL,hL'⟩ := hd
  have hfin := hL'.exists_finite_tube_volume
  rw [hL, Nat.cast_ofNat] at hfin
  obtain ⟨R,hR,hn⟩ := local_two hfin hi heq hsx (ae_iff.mpr (hacx (ae_iff.mp hfull)))
  obtain ⟨k,hk,r,hr,hsup⟩ := hx
  refine ⟨_, (isClosed_centerBlock f.toHomeomorph hcont _ k).measurableSet,
    ⟨BackwardBlock.of_subset (half_pos hc) hk (Subset.refl _)⟩, min R r, lt_min hR hr, ?_, ?_⟩
  · exact fun y hy => hsup fun i =>
      (hy i).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le)
  · refine measure_mono_null ?_ hn
    intro y hy
    exact ⟨fun i =>
      (hy.1 i).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.exp_pos _).le), hy.2⟩

end
end LedrappierYoung.Vertical
