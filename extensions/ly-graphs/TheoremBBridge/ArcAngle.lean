import TheoremDPerturbation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# From projective chord to the unoriented angle

The antipodal observation has diameter at most two in the frame.
Its angular metric is uniformly comparable to its chord metric.
-/

open Manifold Bundle RenormalisationCLT.Pesin
open LedrappierYoung.StrongArc
open scoped ContDiff InnerProductSpace

namespace LedrappierYoung.Vertical

noncomputable section

def chordAngle (d : ℝ) := 2 * Real.arcsin (d/2)

theorem chordAngle_bounds (d : ℝ) (h : 0 ≤ d) (hu : d ≤ 2) :
    d ≤ chordAngle d ∧ chordAngle d ≤ Real.pi / 2 * d := by
  have h₀ := Real.arcsin_nonneg.mpr (show 0 ≤ d/2 by positivity)
  have hs : Real.sin (Real.arcsin (d/2)) = d/2 :=
    Real.sin_arcsin (by linarith) (by linarith)
  have h₁ := Real.sin_le h₀
  have h₂ := Real.mul_le_sin h₀ (Real.arcsin_le_pi_div_two _)
  rw [hs] at h₁ h₂
  rw [div_mul_eq_mul_div,div_le_iff₀ Real.pi_pos] at h₂
  unfold chordAngle
  constructor <;> linarith

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "TX(" d "," N ")" => (fun z : N => TangentSpace I(d) z)

variable {M : Type} [MetricSpace M] [ChartedSpace E(3) M] [IsManifold I(3) ∞ M]
    [RiemannianBundle TX(3,M)] {α : ℝ} {f : C1PlusHolderDiffeo I(3) M α}
    {C : ∀ y : M, Submodule ℝ (TangentSpace I(3) y)}

theorem observed_le_two {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (Q : SmoothFrame 3 M W) (H : InvariantTangentLine 3 f C) (x y : M) :
    dist (Q.observation (f := f) H x) (Q.observation (f := f) H y) ≤ 2 := by
  obtain ⟨v,hv,hv'⟩ := Q.exists_unit H x
  obtain ⟨w,hw,hw'⟩ := Q.exists_unit H y
  rw [(Q.observation_eq_iff H x _).mpr ⟨hv,hv'⟩, (Q.observation_eq_iff H y _).mpr ⟨hw,hw'⟩]
  apply (dist_antipodes_le v w).trans
  rw [dist_eq_norm]
  exact (norm_sub_le _ _).trans (by rw [hv,hw]; norm_num)

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Changing the sign of either unit vector leaves the acute angle unchanged. -/
theorem chordAngle_eq_arccos (v w : W) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    chordAngle (chord v w) = Real.arccos |⟪v,w⟫_ℝ| := by
  have hs := norm_sub_sq_real w v
  have ha := norm_add_sq_real w v
  rw [hw,hv,real_inner_comm] at hs ha
  have he : chord v w ^ 2 = 2 - 2 * |⟪v,w⟫_ℝ| := by
    rcases le_total 0 ⟪v,w⟫_ℝ with h | h
    · have hd : ‖w-v‖ ≤ ‖w+v‖ :=
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
      rw [chord,min_eq_left hd,abs_of_nonneg h]
      linarith
    · have hd : ‖w+v‖ ≤ ‖w-v‖ :=
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
      rw [chord,min_eq_right hd,abs_of_nonpos h]
      linarith
  have h₀ : 0 ≤ chord v w := le_min (norm_nonneg _) (norm_nonneg _)
  have h₂ : chord v w ≤ 2 :=
    (min_le_left _ _).trans ((norm_sub_le w v).trans (by rw [hw,hv]; norm_num))
  have hh := Real.sin_sq_add_cos_sq (Real.arcsin (chord v w / 2))
  have hsin : Real.sin (Real.arcsin (chord v w / 2)) = chord v w / 2 :=
    Real.sin_arcsin (by linarith) (by linarith)
  rw [hsin] at hh
  have hc : Real.cos (chordAngle (chord v w)) = |⟪v,w⟫_ℝ| := by
    rw [chordAngle, Real.cos_two_mul]
    linarith
  rw [← hc,Real.arccos_cos]
  · exact h₀.trans (chordAngle_bounds _ h₀ h₂).1
  · unfold chordAngle
    linarith [Real.arcsin_le_pi_div_two (chord v w / 2)]

theorem observed_eq_arccos (Q : SmoothFrame 3 M W) (H : InvariantTangentLine 3 f C)
    (x y : M) (v w : W) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hx : Q.q x v ∈ C x) (hy : Q.q y w ∈ C y) :
    chordAngle (dist (Q.observation H x) (Q.observation H y)) = Real.arccos |⟪v,w⟫_ℝ| := by
  rw [(Q.observation_eq_iff H x _).mpr ⟨hv,hx⟩, (Q.observation_eq_iff H y _).mpr ⟨hw,hy⟩,
    dist_antipodes, chordAngle_eq_arccos _ _ hv hw]

end
end LedrappierYoung.Vertical
