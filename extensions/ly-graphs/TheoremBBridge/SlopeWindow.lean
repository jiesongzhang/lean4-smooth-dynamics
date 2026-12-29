import TheoremBBridge.SlopeWindowFrame
import TheoremBBridge.VerticalOrient
import RenormalisationCLT.Pesin.RegularityReduction

/-!
# A common perturbation radius for both signs of Theorem D

The hypotheses use the forward derivative and the unoriented line
observations. A fixed transverse height on the model centre remains
transverse throughout a possibly smaller neighbourhood.
-/

open MeasureTheory Manifold Bundle Filter Set
open RenormalisationCLT.Pesin
open scoped Topology ContDiff

namespace LedrappierYoung.StrongArc

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "TX(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

variable {M : Type} [MetricSpace M] [ChartedSpace E(3) M] [IsManifold I(3) ∞ M]
    [RiemannianBundle TX(3,M)]
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

namespace SmoothFrame

variable (Q : SmoothFrame 3 M W) {α : ℝ}
    {L : Fin 3 → ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}
open LedrappierYoung.Vertical
open scoped Manifold

omit [FiniteDimensional ℝ W] in
theorem transverse_of_angle (f : C1PlusHolderDiffeo I(3) M α)
    {C : ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}
    (h : InvariantTangentLine 3 f C) (z : W →L[ℝ] ℝ) (e : W)
    (hd : ∀ x, dist (Q.observation h x) (antipodes e) < |z e| / (1 + ‖z‖)) :
    Transverse Q C z := by
  intro x w hw hw' he
  let u := ‖w‖⁻¹ • w
  have hu : ‖u‖ = 1 := by
    rw [show u = ‖w‖⁻¹ • w from rfl,norm_smul,Real.norm_eq_abs,abs_inv,
      abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw')]
  have hm : Q.q x u ∈ C x := by
    unfold u
    rw [map_smul]
    exact (C x).smul_mem _ hw
  have hz : z u = 0 := by unfold u; rw [map_smul,he,smul_zero]
  have hb := antipodes_norm_le z u e
  rw [hz,norm_zero,zero_sub,abs_neg,Real.norm_eq_abs,abs_abs,
    ← (Q.observation_eq_iff h x u).mpr ⟨hu,hm⟩] at hb
  have hh := (lt_div_iff₀' (by positivity : 0 < 1 + ‖z‖)).mp (hd x)
  rw [add_mul,one_mul] at hh
  exact hh.not_ge (hb.trans (le_add_of_nonneg_left dist_nonneg))

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    [IsContMDiffRiemannianBundle I(3) ∞ E(3) TX(3,M)]

/-- It suffices to prescribe the lengths of the three model images. -/
theorem exists_window (A : W →L[ℝ] W) (e : Fin 3 → W)
    (hs : ‖A (e 0)‖ < 1) (hc : ‖A (e 1)‖ = 1) (hu : 1 < ‖A (e 2)‖) :
    ∃ ε > 0, ∀ (f : M ≃ₘ^2⟮I(3), I(3)⟯ M)
      {L : Fin 3 → ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}
      (hL : ∀ i, InvariantTangentLine 3 f (L i)),
      (∀ x, ‖(Q.action (C1PlusHolderDiffeo.ofContMDiffTwo f) x).toContinuousLinearMap - A‖ < ε) →
      (∀ i x, dist (Q.observation (f := C1PlusHolderDiffeo.ofContMDiffTwo f) (hL i) x)
        (antipodes (e i)) < ε) →
      ∀ (μ : Measure M) [IsProbabilityMeasure μ], RateWindow μ f L := by
  refine ⟨windowRadius A e,windowRadius_pos hs hu,?_⟩
  intro f L hL hD hE μ hμ
  exact Q.window A e hs hc hu (C1PlusHolderDiffeo.ofContMDiffTwo f) hL
    (fun x => (hD x).le) (fun i x => (hE i x).le) μ

/-- The height need only be nonzero on the model centre. -/
theorem exists_window_transverse (A : W →L[ℝ] W) (e : Fin 3 → W)
    (hs : ‖A (e 0)‖ < 1) (hc : ‖A (e 1)‖ = 1) (hu : 1 < ‖A (e 2)‖)
    (z : W →L[ℝ] ℝ) (hz : z (e 1) ≠ 0) :
    ∃ ε > 0, ∀ (f : M ≃ₘ^2⟮I(3), I(3)⟯ M)
      {L : Fin 3 → ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}
      (hL : ∀ i, InvariantTangentLine 3 f (L i)),
      (∀ x, ‖(Q.action (C1PlusHolderDiffeo.ofContMDiffTwo f) x).toContinuousLinearMap - A‖ < ε) →
      (∀ i x, dist (Q.observation (f := C1PlusHolderDiffeo.ofContMDiffTwo f) (hL i) x)
        (antipodes (e i)) < ε) →
      ∀ (μ : Measure M) [IsProbabilityMeasure μ], RateWindow μ f L ∧ Transverse Q (L 1) z := by
  obtain ⟨ε,hε,h⟩ := Q.exists_window A e hs hc hu
  let b := |z (e 1)| / (1 + ‖z‖)
  have hb : 0 < b := div_pos (abs_pos.mpr hz) (by positivity)
  refine ⟨min ε b,lt_min hε hb,?_⟩
  intro f L hL hD hE μ hμ
  refine ⟨h f hL (fun x => (lt_min_iff.mp (hD x)).1)
    (fun i x => (lt_min_iff.mp (hE i x)).1) μ,?_⟩
  exact Q.transverse_of_angle (C1PlusHolderDiffeo.ofContMDiffTwo f) (hL 1) z (e 1)
    (fun x => (lt_min_iff.mp (hE 1 x)).2)

/-- Signed eigenvalues allow the model to reverse any of the three lines. -/
theorem exists_window_of_eigenlines (A : W →L[ℝ] W) (e : Fin 3 → W) (r : Fin 3 → ℝ)
    (he : ∀ i, ‖e i‖ = 1) (hA : ∀ i, A (e i) = r i • e i)
    (hs : |r 0| < 1) (hc : |r 1| = 1) (hu : 1 < |r 2|) :
    ∃ ε > 0, ∀ (f : M ≃ₘ^2⟮I(3), I(3)⟯ M)
      {L : Fin 3 → ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}
      (hL : ∀ i, InvariantTangentLine 3 f (L i)),
      (∀ x, ‖(Q.action (C1PlusHolderDiffeo.ofContMDiffTwo f) x).toContinuousLinearMap - A‖ < ε) →
      (∀ i x, dist (Q.observation (f := C1PlusHolderDiffeo.ofContMDiffTwo f) (hL i) x)
        (antipodes (e i)) < ε) →
      ∀ (μ : Measure M) [IsProbabilityMeasure μ], RateWindow μ f L := by
  have h (i : Fin 3) : ‖A (e i)‖ = |r i| := by
    rw [hA,norm_smul,he,mul_one,Real.norm_eq_abs]
  exact Q.exists_window A e ((h 0).trans_lt hs) ((h 1).trans hc) (hu.trans_eq (h 2).symm)

end SmoothFrame
end LedrappierYoung.StrongArc
