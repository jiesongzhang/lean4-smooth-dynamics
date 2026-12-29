import TheoremBBridge.SlopeWindow

/-!
# Transverse directions in a prescribed cone

A nonzero model height and a vanishing transverse coordinate impose a
uniform cone on nearby directions. The estimate is homogeneous and
does not require continuous oriented generators.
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

omit [FiniteDimensional ℝ W] in
theorem exists_cone {α : ℝ} (e : W) (z u : W →L[ℝ] ℝ)
    (hz : z e ≠ 0) (hu : u e = 0) :
    ∃ ε > 0, ∀ (f : C1PlusHolderDiffeo I(3) M α)
      {C : ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}
      (h : InvariantTangentLine 3 f C),
      (∀ x, dist (Q.observation h x) (antipodes e) < ε) →
      Transverse Q C z ∧ ∀ x w, Q.q x w ∈ C x → |u w| ≤ |z w| / 3 := by
  have hp : 0 < 1 + ‖z‖ + 3 * ‖u‖ := by positivity
  refine ⟨|z e| / (1 + ‖z‖ + 3 * ‖u‖),div_pos (abs_pos.mpr hz) hp,?_⟩
  intro f C h hd
  refine ⟨Q.transverse_of_angle f h z e (fun x => (hd x).trans_le ?_),?_⟩
  · exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
      (le_add_of_nonneg_right (by positivity))
  intro x w hw
  obtain ⟨v,hv,hm⟩ := Q.exists_unit h x
  have h₀ : Q.q x v ≠ 0 := norm_ne_zero_iff.mp
    (((Q.q x).norm_map v).trans_ne (hv.trans_ne one_ne_zero))
  rw [h.span hm h₀] at hw
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hw
  have he : a • v = w := (Q.q x).injective (by rwa [map_smul])
  have h₁ := antipodes_norm_le u v e
  have h₂ := antipodes_norm_le z v e
  have h₃ := (lt_div_iff₀' hp).mp (hd x)
  rw [(Q.observation_eq_iff h x v).mpr ⟨hv,hm⟩] at h₃
  rw [hu,norm_zero,sub_zero,Real.norm_eq_abs,abs_abs] at h₁
  simp only [Real.norm_eq_abs] at h₂
  have hk : |u v| ≤ |z v| / 3 := by
    linarith only [h₁,(abs_le.mp h₂).1,h₃,show 0 ≤ dist (antipodes v) (antipodes e) from dist_nonneg]
  rw [← he,map_smul,map_smul,smul_eq_mul,smul_eq_mul,abs_mul,abs_mul,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hk (abs_nonneg _)

end SmoothFrame
end LedrappierYoung.StrongArc
