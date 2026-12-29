import TheoremBBridge.SurfaceOrbit
import TheoremBBridge.CLCenter
import TheoremBBridge.CUPlane

/-!
# Center curves on a center-unstable surface

The one-sided and two-sided sequence spaces have different weights.
The two-sided bound implies the weaker backward estimate. This puts a
whole family of center curves inside each surface, including its germ at
every point. A continuous acceleration field controls their second jets
in the original frame.
-/

open Filter Set
open scoped Topology

namespace LedrappierYoung.StrongArc.Cone.SheetOrbit
noncomputable section
local notation "D" => ℝ × ℝ
local notation "Y" => (ℝ × ℝ) × ℝ

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : Coeff ≃ₜ Coeff} {ρ : ℝ} {x : Coeff} {G : D → Coeff}
    {p : Coeff → Coeff}

def HasAcceleration (p : Coeff → Coeff) : Prop :=
  ∃ j : Coeff → Coeff, Continuous j ∧ ∀ g : ℝ → Coeff,
    (∀ t, HasDerivAt g (p (g t)) t) →
    ContDiff ℝ 2 g ∧ ∀ t, HasDerivAt (fun s => p (g s)) (j (g t)) t

/-- Joint continuity concerns the two derivatives along curves only. -/
structure Curves (b : Coeff ≃L[ℝ] W) (p : Coeff → Coeff)
    (G : D → Coeff) (c : D → ℝ → W) : Prop where
  start : ∀ u, c u 0 = b (G u)
  velocity : ∀ u t, deriv (c u) t = b (p (b.symm (c u t)))
  smooth : ∀ u, ContDiff ℝ 2 (c u)
  pos : Continuous (fun q : Y => c q.1 q.2)
  first : Continuous (fun q : Y => deriv (c q.1) q.2)
  second : Continuous (fun q : Y => deriv (deriv (c q.1)) q.2)
  contained : ∀ S ∈ 𝓝 (0 : D), ∀ᶠ q in 𝓝 (0 : Y), c q.1 q.2 ∈ (b ∘ G) '' S

theorem Plane.curves (H : Plane F ρ x G) (hρ : 0 ≤ ρ)
    (b : Coeff ≃L[ℝ] W) (hp : Continuous p) (hj : HasAcceleration p)
    {g : Coeff → ℝ → Coeff} (hc : Continuous (fun q : Coeff × ℝ => g q.1 q.2))
    (hz : ∀ y, g y 0 = y) (hd : ∀ y t, HasDerivAt (g y) (p (g y t)) t)
    (h : ∀ y t, Related F ρ (g y t) y) : ∃ c, Curves b p G c := by
  obtain ⟨j, hj, hjet⟩ := hj
  let c (u : D) := b ∘ g (G u)
  have hv (u : D) : deriv (c u) = b ∘ p ∘ g (G u) := by
    funext t
    exact (b.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hd _ _)).deriv
  have ha (u : D) : deriv (deriv (c u)) = b ∘ j ∘ g (G u) := by
    rw [hv]
    funext t
    exact (b.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      ((hjet (g (G u)) (hd _)).2 t)).deriv
  have ht : Continuous (fun q : Y => g (G q.1) q.2) :=
    hc.comp ((H.continuous.comp continuous_fst).prodMk continuous_snd)
  refine ⟨c, fun u => congrArg b (hz _), ?_, ?_, b.continuous.comp ht, ?_, ?_, ?_⟩
  · intro u t
    rw [hv]
    simp only [Function.comp_apply, c, b.symm_apply_apply]
  · exact fun u => b.contDiff.comp (hjet _ (hd (G u))).1
  · simp only [hv]
    exact b.continuous.comp (hp.comp ht)
  · simp only [ha]
    exact b.continuous.comp (hj.comp ht)
  intro S hS
  filter_upwards [H.saturated hρ hc hz h S hS] with q hq
  obtain ⟨u, hu, hu'⟩ := hq
  exact ⟨u, hu, congrArg b hu'⟩


theorem exists_surface (b : Coeff ≃L[ℝ] W)
    (hF : ContDiff ℝ 1 F) {r : Fin 3 → ℝ} {δ γ : ℝ}
    (H : Narrow (fderiv ℝ F) r δ γ) (hs : |r 0| < 1)
    (hc : |r 1| = 1) (hf : 1 < |r 2|)
    (P : Line F.toEquiv (fderiv ℝ F) 1 p) (hj : HasAcceleration p) (x : Coeff) :
    ∃ G : D → Coeff, Plane F ((|r 0| + 1)/2) x G ∧
      ContDiff ℝ 1 (b ∘ G) ∧ Function.Injective (fderiv ℝ (b ∘ G) 0) ∧
      ∃ c, Curves b p G c := by
  obtain ⟨G, h0, hG, hi, hu, hv⟩ := CU.exists_plane F hF H hs hc hf x
  have HG : Plane F ((|r 0| + 1)/2) x G := ⟨h0, hG.continuous, hu, hv⟩
  obtain ⟨g, hg, hz, hd, ht⟩ := Center.center_curves hF H hc P
  refine ⟨G, HG, b.contDiff.comp hG, ?_, HG.curves (by positivity) b P.cont hj
    hg hz hd (fun y t => ⟨|t|, ht y t⟩)⟩
  rw [fderiv_comp _ b.differentiableAt (hG.differentiable one_ne_zero 0),
    b.hasFDerivAt.fderiv]
  exact b.injective.comp hi

end
end LedrappierYoung.StrongArc.Cone.SheetOrbit
