/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.SpectralReturn
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Topology.VectorBundle.Riemannian

/-!
# Wall retractions on a parametrized stable manifold

The contraction hypothesis concerns the derivative of the original
diffeomorphism on the tangent space at its fixed point. The chart used
for the local Hölder bound can distort that norm. Derivative conjugacy
preserves the spectral radius, so the spectral criterion still applies.
-/

@[expose] public section

open Function Filter Bundle
open scoped Manifold ContDiff Topology

namespace SmoothDynamics.RankOne

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem radius_le_of_conjugacy {T : V →L[ℝ] V} {A : E →L[ℝ] E}
    (L : V ≃L[ℝ] E) (h : Semiconj L T A) : gelfandRadius A ≤ gelfandRadius T := by
  let P := L.toContinuousLinearMap
  let Q := L.symm.toContinuousLinearMap
  refine gelfandRadius_le_of_norm_pow_le (‖P‖ * ‖Q‖) (fun n ↦ ?_)
  have he (v : V) : L ((T ^ n) v) = (A ^ n) (L v) := by
    induction n generalizing v with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ, pow_succ]
      change L ((T ^ n) (T v)) = (A ^ n) (A (L v))
      rw [ih, h v]
  have hn : A ^ n = P.comp ((T ^ n).comp Q) := by
    ext x
    change (A ^ n) x = L ((T ^ n) (L.symm x))
    rw [he, L.apply_symm_apply]
  rw [hn]
  refine (P.opNorm_comp_le ((T ^ n).comp Q)).trans ?_
  refine (mul_le_mul_of_nonneg_left ((T ^ n).opNorm_comp_le Q) (norm_nonneg P)).trans ?_
  rw [← mul_assoc, mul_right_comm]

/-- A change of linear coordinates preserves the spectral radius. -/
theorem radius_eq_of_conjugacy {T : V →L[ℝ] V} {A : E →L[ℝ] E}
    (L : V ≃L[ℝ] E) (h : Semiconj L T A) : gelfandRadius A = gelfandRadius T := by
  refine le_antisymm (radius_le_of_conjugacy L h) (radius_le_of_conjugacy L.symm ?_)
  intro v
  apply L.injective
  rw [h, L.apply_symm_apply, L.apply_symm_apply]

variable {F H M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
    [TopologicalSpace M] [ChartedSpace H M]

/-- Identify source and target tangent spaces at a fixed point only. -/
noncomputable def returnDerivative (f : M ≃ₘ⟮I, I⟯ M) {p : M} (_hp : f p = p) :
    TangentSpace I p →L[ℝ] TangentSpace I p :=
  (tangentSpaceCast I (f p) p).toContinuousLinearMap.comp (mfderiv I I f p)

/-- Conjugate a diffeomorphism by the chosen global parametrization of the leaf. -/
noncomputable def inLeafChart (e : M ≃ₘ⟮I, 𝓘(ℝ, E)⟯ E) (f : M ≃ₘ⟮I, I⟯ M) :
    E ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E :=
  e.symm.trans (f.trans e)

/-- The chart intertwines every map with its coordinate expression. -/
theorem inLeafChart_semiconj (e : M ≃ₘ⟮I, 𝓘(ℝ, E)⟯ E) (f : M ≃ₘ⟮I, I⟯ M) :
    Semiconj e f (inLeafChart e f) := by
  intro x
  change e (f x) = e (f (e.symm (e x)))
  rw [e.symm_apply_apply]

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The tangent return and its expression in any leaf chart have the
same spectral radius even when the chart is far from an isometry. -/
theorem return_radius_in_chart (e : M ≃ₘ⟮I, 𝓘(ℝ, E)⟯ E) (f : M ≃ₘ⟮I, I⟯ M)
    {p : M} (hp : f p = p) :
    gelfandRadius (fderiv ℝ (inLeafChart e f) (e p)) = gelfandRadius (returnDerivative f hp) := by
  let L := (e.mfderivToContinuousLinearEquiv (by simp) p).trans
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (e p))
  have hL (v : TangentSpace I p) : L v = mvfderiv I e p v := by
    change NormedSpace.fromTangentSpace (𝕜 := ℝ) (e p)
      ((e.mfderivToContinuousLinearEquiv (by simp) p).toContinuousLinearMap v) = _
    rw [e.mfderivToContinuousLinearEquiv_coe]
    rfl
  apply radius_eq_of_conjugacy L
  intro v
  have h₁ := mvfderiv_comp_apply_of_eq p (e.mdifferentiable (by simp) p)
    (f.mdifferentiable (by simp) p) hp v
  have h₂ := mvfderiv_comp_apply p ((inLeafChart e f).mdifferentiable (by simp) (e p))
    (e.mdifferentiable (by simp) p) v
  have he : e ∘ f = inLeafChart e f ∘ e := funext (inLeafChart_semiconj e f)
  rw [he, h₂, mvfderiv_eq_fderiv] at h₁
  rw [hL, hL]
  exact h₁.symm

variable {X G N Y : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace N]
    {J : ModelWithCorners ℝ G N} [TopologicalSpace Y] [ChartedSpace N Y]

omit [RiemannianBundle fun x : M ↦ TangentSpace I x] in
/-- Restrict an ambient smooth extension to a parent plaque. Only the
germ of a smooth left inverse to the inclusion is needed. -/
theorem smooth_restriction_of_extension (h : X ≃ₜ Y) (i : Y → M) (b : M → Y)
    (hi : ContMDiffAt J I ∞ i (h 0)) (hb : ContMDiffAt I J ∞ b (i (h 0)))
    (hbi : ∀ᶠ y in 𝓝 (h 0), b (i y) = y)
    {proj : X → X} (hp : ContinuousAt proj 0) (hp0 : proj 0 = 0)
    {R : M → M} (hR : ContMDiffAt I I ∞ R (i (h 0)))
    (he : ∀ᶠ x in 𝓝 (0 : X), R (i (h x)) = i (h (proj x))) :
    ContMDiffAt J J ∞ (h ∘ proj ∘ h.symm) (h 0) := by
  have hR0 : (R ∘ i) (h 0) = i (h 0) := by
    rw [comp_apply, he.self_of_nhds, hp0]
  have hb' : ContMDiffAt I J ∞ b ((R ∘ i) (h 0)) := by rwa [hR0]
  refine (hb'.comp (h 0) (hR.comp (h 0) hi)).congr_of_eventuallyEq ?_
  have hh : Tendsto h.symm (𝓝 (h 0)) (𝓝 0) := by
    simpa only [h.symm_apply_apply] using h.symm.continuous.tendsto (h 0)
  have ht : Tendsto proj (𝓝 0) (𝓝 0) := by simpa only [hp0] using hp.tendsto
  have ht' := (h.continuous.tendsto 0).comp (ht.comp hh)
  filter_upwards [hh.eventually he, ht'.eventually hbi] with y hy hy'
  change R (i (h (h.symm y))) = i (h (proj (h.symm y))) at hy
  rw [h.apply_symm_apply] at hy
  change h (proj (h.symm y)) = b (R (i y))
  rw [hy]
  exact hy'.symm

variable [FiniteDimensional ℝ E] {θ : ℝ}

/-- Smoothness of a wall retraction on a manifold plaque. The stable
leaf is supplied with a global parametrization. No parametrization by
smooth global coordinates is required on the parent plaque. -/
theorem smooth_wall_on_manifold (e : M ≃ₘ⟮I, 𝓘(ℝ, E)⟯ E) (f : M ≃ₘ⟮I, I⟯ M)
    {p : M} (he : e p = 0) (hf : f p = p)
    (ha : ∀ x, Tendsto (fun n ↦ f^[n] x) atTop (𝓝 p))
    (hc : gelfandRadius (returnDerivative f hf) < 1)
    (A : X → X) (h : X ≃ₜ Y) (hA : A 0 = 0)
    (i : Y → M) (b : M → Y) (hi0 : i (h 0) = p)
    (his : ContMDiffAt J I ∞ i (h 0)) (hbs : ContMDiffAt I J ∞ b p)
    (hbi : ∀ᶠ y in 𝓝 (h 0), b (i y) = y)
    (hconj : Semiconj (i ∘ h) A f)
    {B q L r : ℝ} (hB : 0 ≤ B) (hq : 0 < q) (hq' : q < 1)
    (hdec : ∀ n x y, ‖A^[n] x - A^[n] y‖ ≤ B * q ^ n * ‖x - y‖)
    (hr : 0 < r) (hL : 0 ≤ L) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hl : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖e (i (h x)) - e (i (h y))‖ ≤ L * ‖x - y‖ ^ θ)
    (proj : X → X) (hp : ContinuousAt proj 0) (hp0 : proj 0 = 0)
    (D : ℕ → X ≃ X) (k : ℕ → M ≃ₘ⟮I, I⟯ M)
    (hh : ∀ n, Semiconj (i ∘ h) (D n) (k n))
    (hk : ∀ n, Semiconj (k n) f f)
    (hcomm : ∀ n x, D n (proj x) = proj (D n x))
    (d : ℕ) (hend : ∀ x, ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      ‖D n (proj x)‖ + ‖(D n).symm (proj x)‖ ≤ C * (1 + (n : ℝ)) ^ d)
    (hfast : ∀ x, ∃ C t : ℝ, 0 ≤ C ∧ 0 ≤ t ∧ t < 1 ∧
      ∀ n, ‖D n x - D n (proj x)‖ ≤ C * t ^ n) :
    ContMDiffAt J J ∞ (h ∘ proj ∘ h.symm) (h 0) := by
  let g := inLeafChart e f
  let w := fun n ↦ inLeafChart e (k n)
  have hg : Semiconj e f g := inLeafChart_semiconj e f
  have hw (n : ℕ) : Semiconj e (k n) (w n) := inLeafChart_semiconj e (k n)
  have hg0 : g 0 = 0 := by rw [← he, ← hg p, hf]
  have hgc : gelfandRadius (fderiv ℝ g 0) < 1 := by
    rw [← he, return_radius_in_chart e f hf]
    exact hc
  have hga (x : E) : Tendsto (fun n ↦ g^[n] x) atTop (𝓝 0) := by
    have h' := (e.continuous.tendsto p).comp (ha (e.symm x))
    rw [he] at h'
    exact h'.congr fun n ↦ ((hg.iterate_right n) (e.symm x)).trans
      (congrArg (g^[n]) (e.apply_symm_apply x))
  have hkw (n : ℕ) : Semiconj (w n) g g := by
    intro y
    obtain ⟨x, rfl⟩ := e.toEquiv.surjective y
    change w n (g (e x)) = g (w n (e x))
    rw [← hg x, ← hw n, ← hw n, ← hg, hk n x]
  let z := e ∘ i ∘ h
  have hz : z 0 = 0 := by rw [show z 0 = e (i (h 0)) from rfl, hi0, he]
  have hct : ContinuousAt z 0 :=
    e.continuous.continuousAt.comp (his.continuousAt.comp h.continuous.continuousAt)
  obtain ⟨R, hR, _, hproj⟩ := exists_wall_extension_of_spectral_return g.toHomeomorph
    (contMDiff_iff_contDiff.mp g.contMDiff) (contMDiff_iff_contDiff.mp g.symm.contMDiff)
    hg0 hga hgc A z hz hct hA (hg.comp_left hconj) hB hq hq' hdec hr hL hθ hθ' hl proj hp hp0
    D (fun n ↦ (w n).toHomeomorph) (fun n ↦ contMDiff_iff_contDiff.mp (w n).contMDiff)
    (fun n ↦ contMDiff_iff_contDiff.mp (w n).symm.contMDiff)
    (fun n ↦ (hw n).comp_left (hh n)) hkw hcomm d hend hfast
  refine smooth_restriction_of_extension h i b his (by rwa [hi0]) hbi hp hp0
    (R := e.symm ∘ R ∘ e) ?_ ?_
  · have hR' : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ R (e (i (h 0))) := by
      rw [hi0, he]
      exact contMDiffAt_iff_contDiffAt.mpr hR
    exact e.symm.contMDiffAt.comp _ (hR'.comp _ e.contMDiffAt)
  · filter_upwards [hproj] with x hx
    exact (congrArg e.symm hx).trans (e.symm_apply_apply _)

end SmoothDynamics.RankOne
