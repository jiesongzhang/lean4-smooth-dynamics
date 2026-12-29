import TheoremBBridge.SurfaceWindow
import TheoremBBridge.SurfaceStrong
import TheoremBBridge.SlopeUnstableTorus
import TheoremBBridge.ArcQuotient
import TheoremBBridge.VerticalTangency

/-!
# Lifted center curves in the geometric frame

The two cone tests use the zeroth and last eigenbasis coordinates.
They give a nonzero generator with center coordinate one without an
orientation choice. This is the parametrization used by the two-sided
sequence construction.
-/

open MeasureTheory Manifold Bundle Filter Set
open scoped Topology Manifold ContDiff
open RenormalisationCLT.Pesin InvariantGraphs

namespace LedrappierYoung.Vertical

noncomputable section
local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "TX(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

open LedrappierYoung.StrongArc LedrappierYoung.StrongArc.Cone
open LedrappierYoung.StrongArc.Cone.SheetOrbit

variable {M W : Type} [MetricSpace M] [ChartedSpace E(3) M] [IsManifold I(3) ∞ M]
    [RiemannianBundle TX(3,M)] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {Q : SmoothFrame 3 M W}
    {C L : ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}
    {r : Fin 3 → ℝ} {δ γ : ℝ} {p : M → Coeff}

namespace FlatQuotient

set_option maxHeartbeats 1400000
open ProjectiveModel

theorem center_tolerance (Q : SmoothFrame 3 M W) (b : Coeff ≃L[ℝ] W)
    (A : W →L[ℝ] W) (r : Fin 3 → ℝ)
    (hA : ∀ i, A (column b i) = r i • column b i)
    (hs : |r 0| < 1) (hc : r 1 = 1) (hf : 1 < |r 2|) :
    ∃ ε > (0 : ℝ), ∀ (f : C1PlusHolderDiffeo I(3) M 1)
      {C : ∀ x : M, Submodule ℝ (TangentSpace I(3) x)} (hC : InvariantTangentLine 3 f C),
      (∀ x, ‖(Q.action f x).toContinuousLinearMap - A‖ < ε) →
      (∀ x, dist (Q.observation hC x) (antipodes (column b 1)) < ε) →
      (∃ p, Cone.Line f.toHomeomorph.toEquiv (Q.inBasis b f) 1 p ∧
        ∀ x, Q.q x (b (p x)) ∈ C x) ∧
      ∃ δ γ : ℝ, Narrow (Q.inBasis b f) r δ γ ∧ 5 * δ < γ := by
  obtain ⟨ε, hε, hh⟩ := surface_tolerance (X := M) b A hA hs (by rw [hc, abs_one]) hf
  obtain ⟨d, hd, h₀⟩ := Q.exists_cone (α := 1) (column b 1) (row b 1) (row b 0)
    (by simp) (by simp)
  obtain ⟨g, hg, h₂⟩ := Q.exists_cone (α := 1) (column b 1) (row b 1) (row b 2)
    (by simp) (by simp)
  refine ⟨min ε (min d g), lt_min hε (lt_min hd hg), ?_⟩
  intro f C hC hD hE
  simp only [lt_min_iff] at hD hE
  refine ⟨Q.normalize b hC ?_, hh (fun x => (Q.action f x).toContinuousLinearMap)
    (fun x => (hD x).1)⟩
  intro x v hv
  have he (k : Fin 3) : row b k (b v) = v k := congrFun (b.symm_apply_apply _) k
  have h0 := (h₀ f hC (fun y => (hE y).2.1)).2 x _ hv
  have h2 := (h₂ f hC (fun y => (hE y).2.2)).2 x _ hv
  simp only [he] at h0 h2
  refine max_eq v fun i => ?_
  fin_cases i
  · exact h0.trans (by linarith [abs_nonneg (v 1)])
  · exact le_rfl
  exact h2.trans (by linarith [abs_nonneg (v 1)])

variable [AddCommGroup M] (B : FlatQuotient Q)

omit [FiniteDimensional ℝ W] in
/-- The weighted parametrization is in coefficient coordinates. The
resulting curves are in the physical frame of the flat quotient. -/
theorem center_plaques (b : Coeff ≃L[ℝ] W) {G : ℝ × ℝ → Coeff}
    {c : (ℝ × ℝ) → ℝ → W} (hp : ∀ x, ‖p x‖ = 1)
    (hm : ∀ x, Q.q x (b (p x)) ∈ C x)
    (h : Curves b (p ∘ B.proj ∘ b) G c) :
    CenterPlaques Q C B.proj (b ∘ G) c := by
  refine ⟨Eventually.of_forall h.start, ?_, h.pos.continuousAt, h.first.continuousAt,
    h.second.continuousAt, Eventually.of_forall (fun q => (h.smooth q.1).contDiffAt),
    Eventually.of_forall ?_, h.contained⟩
  · rw [h.velocity]
    exact b.map_ne_zero_iff.mpr (norm_ne_zero_iff.mp ((hp _).trans_ne one_ne_zero))
  intro q
  rw [h.velocity]
  simp only [Function.comp_apply, b.apply_symm_apply]
  exact hm _

omit [FiniteDimensional ℝ W] in
/-- This statement applies to any lifted strong arc with inverse containment.
It does not require differentiability of the arc in its base point. -/
theorem strong_saturation (b : Coeff ≃L[ℝ] W)
    {T : W → W} {F : Coeff ≃ₜ Coeff} {x : Coeff} {G : ℝ × ℝ → Coeff} {ρ : ℝ}
    (H : Plane F ρ x G) (hT : ∀ v, b (F.symm v) = T (b v))
    (hρ : ρ ≤ 1) (hρ₀ : 0 ≤ ρ)
    (D : LiftedStrongArc Q B.proj T L)
    {a : M → ℝ → M} (he : ∀ p t, a (B.proj p) t = B.proj (D.arc p t)) :
    StrongSaturated a (B.proj ∘ b ∘ G) := by
  have ha (p : W) (s : ℝ) : ‖D.arc p s - p‖ ≤ |s| := by
    simpa only [D.origin, sub_zero] using B.chord D p s 0
  exact H.strong b hT D.back hρ hρ₀ ha D.cont D.origin B.proj a he

end FlatQuotient
end
end LedrappierYoung.Vertical
