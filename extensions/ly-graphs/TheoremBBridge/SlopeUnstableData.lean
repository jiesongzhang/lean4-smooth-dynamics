import TheoremBBridge.SlopeUnstableLift

/-! Turning a derivative tolerance and a tangent-line tolerance into
the cone, expansion and spectral gap used by the weighted graph. -/

open MeasureTheory Manifold Bundle Filter Set
open scoped Topology Manifold ContDiff
open RenormalisationCLT.Pesin

namespace LedrappierYoung.Vertical

noncomputable section
local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "TX(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

open LedrappierYoung.StrongArc LedrappierYoung.StrongArc.Cone
open LedrappierYoung.StrongArc.Cone.Backward

variable {M W : Type} [MetricSpace M] [ChartedSpace E(3) M] [IsManifold I(3) ∞ M]
    [RiemannianBundle TX(3,M)] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {Q : SmoothFrame 3 M W} {z : W →L[ℝ] ℝ}
    {L : ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}

set_option maxHeartbeats 1200000

namespace FlatQuotient

open ProjectiveModel
variable (Q : SmoothFrame 3 M W) (b : Coeff ≃L[ℝ] W)

theorem tangent_tolerance (A : W →L[ℝ] W) (r : Fin 3 → ℝ)
    (hA : ∀ i, A (column b i) = r i • column b i) (hu : ∀ i, ‖column b i‖ = 1)
    (hs : |r 0| < 1) (hc : |r 1| = 1) (hf : 1 < |r 2|) :
    ∃ ε > (0 : ℝ), ∀ (f : C1PlusHolderDiffeo I(3) M 1)
      {L : ∀ x : M, Submodule ℝ (TangentSpace I(3) x)} (hL : InvariantTangentLine 3 f L),
      (∀ x, ‖(Q.action f x).toContinuousLinearMap - A‖ < ε) →
      (∀ x, dist (Q.observation hL x) (antipodes (column b 2)) < ε) →
      (∀ x, 1 < lineExpansion 3 f L x) ∧
      (∃ p, Cone.Line f.toHomeomorph.toEquiv (Q.inBasis b f) 2 p ∧
        ∀ x, Q.q x (b (p x)) ∈ L x) ∧
      (∃ δ γ : ℝ, Narrow (Q.inBasis b f) r δ γ) := by
  obtain ⟨ε,hε,hh⟩ := tolerance (X := M) b A hA hs hc hf zero_lt_one
  obtain ⟨δ,hδ,h₀⟩ := Q.exists_cone (α := 1) (column b 2) (row b 2) (row b 0)
    (by simp) (by simp)
  obtain ⟨γ,hγ,h₁⟩ := Q.exists_cone (α := 1) (column b 2) (row b 2) (row b 1)
    (by simp) (by simp)
  have hh' := (model_lengths b A hA hu hs hc hf).2.2
  let η := (‖A (column b 2)‖ - 1) / (1 + ‖A‖)
  have hη : 0 < η := div_pos (sub_pos.mpr hh') (by positivity)
  refine ⟨min (min ε η) (min δ γ),lt_min (lt_min hε hη) (lt_min hδ hγ),?_⟩
  intro f L hL hD hE
  simp only [lt_min_iff] at hD hE
  refine ⟨fun x => ?_,Q.normalize b hL ?_,?_⟩
  · have h := (Q.line_error f A hL (column b 2) x).trans_lt
      (add_lt_add_of_lt_of_le (hD x).1.2 (mul_le_mul_of_nonneg_left (hE x).1.2.le (norm_nonneg _)))
    have he : η + ‖A‖ * η = ‖A (column b 2)‖ - 1 := by
      rw [← one_add_mul]
      exact mul_div_cancel₀ _ (by positivity)
    rw [he] at h
    linarith only [(abs_lt.mp h).1]
  · have ht (i : Fin 3) (hi : i ≠ 2) (x : M) (v : Coeff) (h : Q.q x (b v) ∈ L x) :
        |v i| ≤ |v 2| := by
      have he (k : Fin 3) : row b k (b v) = v k :=
        congrFun (b.symm_apply_apply _) k
      have hle : |row b i (b v)| ≤ |row b 2 (b v)| / 3 := by
        fin_cases i
        · exact (h₀ f hL (fun y => (hE y).2.1)).2 x _ h
        · exact (h₁ f hL (fun y => (hE y).2.2)).2 x _ h
        contradiction
      rw [he,he] at hle
      linarith [abs_nonneg (v 2)]
    intro x v hv
    refine max_eq v fun i => ?_
    by_cases hi : i = 2
    · exact hi ▸ le_rfl
    exact ht i hi _ _ hv
  obtain ⟨d,g,H,_⟩ := hh (fun x => (Q.action f x).toContinuousLinearMap) (fun x => (hD x).1.1)
  exact ⟨d,g,H⟩

end FlatQuotient
end
end LedrappierYoung.Vertical
