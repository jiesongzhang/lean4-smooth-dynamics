import PesinBridge.AlignedProjection
import PesinBridge.OuterBlock
import PesinBridge.FastBoxConstruction

/-!
# Fast boxes aligned with an arbitrary family of frames

The horizontal and transverse coordinates come from a single linear
isomorphism on the prescribed chart. Every positive measurable subset
of the centers contains an aligned frame, even if the frame field was
chosen without any measurability assumption.
-/

open Filter Topology MeasureTheory Set Bundle Manifold Module
open scoped ContDiff Manifold NNReal
open SmoothDynamics.Pesin RenormalisationCLT.Pesin

namespace InvariantGraphs

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "R(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

variable {k : ℕ} {M : Type} [MetricSpace M] [ChartedSpace E(k) M]
    [IsManifold I(k) ∞ M] [RiemannianBundle R(k,M)]
    [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    {α : ℝ}

set_option maxHeartbeats 1400000 in
/-- Choose a positive compact box inside a prescribed measurable set,
retaining aligned centers in every positive measurable subset. -/
theorem exists_aligned_box (f : C1PlusHolderDiffeo I(k) M α)
    (μ : Measure M) [IsProbabilityMeasure μ] {t : ℝ} {du : ℕ}
    (hg : ∀ᵐ x ∂μ, ∃ L : ImmersedLeaf I(k) M α, L.dim = du ∧
      FastDisk I(k) f.toHomeomorph.toEquiv t x L)
    (hcut : ∀ᵐ x ∂μ, ∀ R : ℝ, Tube f.toHomeomorph.toEquiv t R x ⊆
      FastLeaf f.toHomeomorph.toEquiv t x)
    {D U : Set M} {c : M → E(k)} {K J : ℝ≥0}
    (hD : IsCompact D) (hp : 0 < μ U) (hm : MeasurableSet U) (hn : U ⊆ interior D)
    (hK : LipschitzOnWith K c D) (hJ : ∀ x ∈ D, ∀ y ∈ D, dist x y ≤ J * dist (c x) (c y))
    (hc : ∀ x ∈ D, ContMDiffAt I(k) I(k) 1 c x ∧ Function.Injective (mfderiv I(k) I(k) c x))
    (e : M → (E(du) × E(k-du)) ≃L[ℝ] E(k)) :
    ∃ (b : FastBox μ f.toHomeomorph.toEquiv t k du)
      (Q : E(k) →L[ℝ] (E(du) × E(k-du))),
      b.D = D ∧ (∀ x, (b.π x, b.ρ x) = Q (c x)) ∧ b.A ⊆ U ∧
      (∀ Z ⊆ b.A, MeasurableSet Z → 0 < μ Z → ∃ x ∈ Z,
        ‖Q.comp (e x).toContinuousLinearMap - ContinuousLinearMap.id ℝ (E(du) × E(k-du))‖ ≤ 1 / 4) := by
  let T := f.toHomeomorph.toEquiv
  have hi : Continuous T.symm := f.toHomeomorph.symm.continuous
  have hUD : U ⊆ D := hn.trans interior_subset
  obtain ⟨Q, hQ⟩ := exists_aligned_projection_family k du (k-du)
  let p (i : ℕ) (x : M) := (Q i (c x)).1
  let G (i : ℕ) := {x : M | (Q i).IsInvertible ∧
    ‖(Q i).comp (e x).toContinuousLinearMap - ContinuousLinearMap.id ℝ (E(du) × E(k-du))‖ ≤ 1 / 4}
  have hcont (i : ℕ) : ContinuousOn (p i) D :=
    ((Q i).continuous.comp_continuousOn hK.continuousOn).fst
  have hgood : ∀ᵐ x ∂μ, x ∈ U → ∃ i : ℕ, x ∈ G i ∧ ∃ R : ℚ, 0 < (R : ℝ) ∧
      InjOn (p i) (D ∩ Tube T t (4 * R) x) ∧
      p i x ∈ interior (p i '' (D ∩ Tube T t R x)) := by
    filter_upwards [hg] with x hx hxu
    obtain ⟨L, hdim, hL⟩ := hx
    obtain ⟨hh, hj⟩ := hc x (hUD hxu)
    obtain ⟨i, R, hinv, hdist, hR, hin, him⟩ :=
      hL.exists_aligned_patch hdim (hn hxu) hh hj (e x) hQ
    exact ⟨i, ⟨hinv, hdist⟩, R, hR, hin, him⟩
  obtain ⟨i, R, S, B, hR, hSD, hS, hpos, hB, hblock, anchors⟩ :=
    exists_outer_projection_block hi hD hp hUD hcont hgood
  obtain ⟨_, _, _, ⟨E₀, hE⟩, _⟩ := anchors S Subset.rfl hS.measurableSet hpos
  have hsU : μ (S \ U) = 0 := by
    by_contra h
    obtain ⟨_, hx, hu, _⟩ := anchors (S \ U) sdiff_subset (hS.measurableSet.diff hm)
      (pos_iff_ne_zero.mpr h)
    exact hx.2 hu
  obtain ⟨N, hN, hNm, hz⟩ := exists_measurable_superset_of_null (ae_iff.mp hcut)
  obtain ⟨A, hA, hAc, hAp⟩ := ((hS.measurableSet.inter hm).diff hNm).exists_lt_isCompact
    (show 0 < μ ((S ∩ U) \ N) by
      rw [measure_sdiff_null hz, ← sdiff_sdiff_right_self, measure_sdiff_null hsU]
      exact hpos)
  have hAS : A ⊆ S := hA.trans (sdiff_subset.trans inter_subset_left)
  have hAU : A ⊆ U := hA.trans (sdiff_subset.trans inter_subset_right)
  have hAD := hAS.trans hSD
  obtain ⟨q, hq, hmaps, hcenter, hcoh⟩ :=
    exists_tube_partner hi hD hAc hAD hB (hcont i) hR
      (fun x hx => hblock x (hAS hx))
  let r := fun x => (Q i (c x)).2
  have hcoord (x) : (p i x, r x) = E₀ (c x) := DFunLike.congr_fun hE.symm (c x)
  refine ⟨⟨D, A, B, p i, r, q, R, ?_, hD, hAc, hB, hAD, hAp, hR, ?_, ?_,
    (fun x hx => (hblock x (hAS hx)).2.1), hq, hmaps, hcenter, hcoh, ?_⟩,
    Q i, rfl, fun _ => rfl, hAU, ?_⟩
  · rw [← E₀.toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]
  · exact ⟨_, (Q i).lipschitzWith.comp_lipschitzOnWith hK⟩
  · refine ⟨J * ‖E₀.symm.toContinuousLinearMap‖₊, ?_⟩
    intro x hx y hy
    have hl := E₀.symm.toContinuousLinearMap.lipschitzWith.dist_le_mul (E₀ (c x)) (E₀ (c y))
    simp only [ContinuousLinearEquiv.coe_coe, E₀.symm_apply_apply] at hl
    rw [hcoord, hcoord, NNReal.coe_mul, mul_assoc]
    exact (hJ x hx y hy).trans (mul_le_mul_of_nonneg_left hl J.coe_nonneg)
  · intro x hx u hu
    have hs : ∀ s : ℝ, Tube T t s x ⊆ FastLeaf T t x := by
      by_contra hn'
      exact (hA hx).2 (hN hn')
    exact hs R (hmaps x hx u hu).1.2
  · intro Z hZ hmZ hpZ
    obtain ⟨x, hx, _, _, hdist⟩ := anchors Z (hZ.trans hAS) hmZ hpZ
    exact ⟨x, hx, hdist⟩

end InvariantGraphs
