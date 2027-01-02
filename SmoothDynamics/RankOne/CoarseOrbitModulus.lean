/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarseDisplacement
public import SmoothDynamics.RankOne.CoarsePowers
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity

/-!
# Ambient Hölder estimates along exponential displacements

The manifold has an Anosov element. The model needs only linear
dynamics, an equivariant continuous family of displacements and a
common separation neighborhood for the origin.
-/

@[expose] public section

open Bundle Function Metric Filter Topology Set
open scoped Bundle ContDiff Manifold

namespace SmoothDynamics.RankOne.Coarse

variable {X U W : Type*} [MetricSpace X] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {e : X → W}

omit [MetricSpace X] in
private theorem move_iterate {F : X → X} {T : U ≃L[ℝ] U} {p : X → U → X}
    (hp : ∀ x z, F (p x z) = p (F x) (T z)) (x : X) (z : U) (n : ℕ) :
    F^[n] (p x z) = p (F^[n] x) ((T.toContinuousLinearMap ^ n) z) := by
  rw [clm_pow_iterate]
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', ih, hp, iterate_succ_apply', iterate_succ_apply']

omit [MetricSpace X] in
private theorem move_symm {F : Equiv.Perm X} {T : U ≃L[ℝ] U} {p : X → U → X}
    (hp : ∀ x z, F (p x z) = p (F x) (T z)) (x : X) (z : U) :
    F.symm (p x z) = p (F.symm x) (T.symm z) := by
  apply F.injective
  rw [F.apply_symm_apply, hp, F.apply_symm_apply, T.apply_symm_apply]

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [CompactSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
    [RiemannianBundle (fun x : X ↦ TangentSpace I x)]
    [FiniteDimensional ℝ U] {g : X ≃ₘ⟮I, I⟯ X} {T : U ≃L[ℝ] U}
    {p : X → U → X}

/-- The Hölder estimate from linear parameters to the manifold. -/
theorem holder_displacement (hg : IsAnosov I g) (he : ContMDiff I 𝓘(ℝ, W) ∞ e)
    (hi : ∀ x, Injective (mfderiv I 𝓘(ℝ, W) e x))
    (hc : Continuous (uncurry p)) (hz : ∀ x, p x 0 = x)
    (hp : ∀ x z, g.toEquiv (p x z) = p (g.toEquiv x) (T z)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ θ : ℝ in 𝓝[>] 0, ∃ C : ℝ, 0 < C ∧ ∀ x z, ‖z‖ ≤ δ →
      dist (e (p x z)) (e x) ≤ C * ‖z‖ ^ θ := by
  obtain ⟨n, η, _, hη, hd⟩ := hg.chord_doubling he hi
  let A := T.toContinuousLinearMap ^ n
  let B := T.symm.toContinuousLinearMap ^ n
  let C := ‖A‖ + ‖B‖ + 1
  have hC : 0 < C := by unfold C; positivity
  have ha : Continuous (uncurry (fun x z ↦ dist (e (p x z)) (e x))) :=
    (he.continuous.comp hc).dist (he.continuous.comp continuous_fst)
  apply disk_holder (b := fun _ : X ↦ fun z : U ↦ ‖z‖) ha continuous_snd.norm
    (fun _ _ ↦ norm_nonneg _) (δ := δ) (fun _ _ _ h ↦ norm_eq_zero.mp h) hC
  have hu : ∀ᶠ z in 𝓝 (0 : U), ∀ x ∈ (univ : Set X), dist (p x z) x < η := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro x _
    have h : Continuous (fun v : U × X ↦ dist (p v.2 v.1) v.2) :=
      (hc.comp continuous_swap).dist continuous_snd
    exact h.continuousAt.eventually (gt_mem_nhds (by simpa only [hz, dist_self] using hη))
  have hs : ∀ᶠ z in 𝓝 (0 : U), C * ‖z‖ < δ :=
    (continuous_const.mul continuous_id.norm).continuousAt.eventually
      (gt_mem_nhds (by simpa using hδ))
  filter_upwards [hu, hs] with z h hz' x
  have h₁ : ‖A z‖ ≤ C * ‖z‖ :=
    (A.le_opNorm z).trans (mul_le_mul_of_nonneg_right
      (by unfold C; linarith only [norm_nonneg B]) (norm_nonneg _))
  have h₂ : ‖B z‖ ≤ C * ‖z‖ :=
    (B.le_opNorm z).trans (mul_le_mul_of_nonneg_right
      (by unfold C; linarith only [norm_nonneg A]) (norm_nonneg _))
  have hl := hd _ _ (h x (mem_univ x))
  rw [move_iterate hp, move_iterate (move_symm hp)] at hl
  rcases le_max_iff.mp hl with h' | h'
  · exact ⟨g.toEquiv^[n] x, A z, h₁.trans hz'.le, h', h₁⟩
  · exact ⟨g.toEquiv.symm^[n] x, B z, h₂.trans hz'.le, h', h₂⟩

/-- The reverse estimate uses expansivity and a single fixed point.
It does not require a hyperbolic splitting in the model. -/
theorem inverse_holder_displacement [FiniteDimensional ℝ W]
    (hg : IsAnosov I g) (he : ContMDiff I 𝓘(ℝ, W) ∞ e)
    (hi : ∀ x, Injective (mfderiv I 𝓘(ℝ, W) e x)) (hj : Injective e)
    (hc : Continuous (uncurry p)) (hz : ∀ x, p x 0 = x)
    (hp : ∀ x z, g.toEquiv (p x z) = p (g.toEquiv x) (T z)) {δ : ℝ} (hδ : 0 < δ)
    (hs : ∀ x z, ‖z‖ ≤ δ → p x z = x → z = 0) (x₀ : X) (hx : g.toEquiv x₀ = x₀) :
    ∀ᶠ θ : ℝ in 𝓝[>] 0, ∃ C : ℝ, 0 < C ∧ ∀ x z, ‖z‖ ≤ δ →
      ‖z‖ ≤ C * dist (e (p x z)) (e x) ^ θ := by
  let D := fun x z ↦ dist (e (p x z)) (e x)
  have hd : Continuous (uncurry D) :=
    (he.continuous.comp hc).dist (he.continuous.comp continuous_fst)
  have hzero (x) (z) (h : ‖z‖ ≤ δ) (h' : D x z = 0) : z = 0 :=
    hs _ _ h (hj (dist_eq_zero.mp h'))
  have h₀ : ∀ᶠ z in 𝓝 (0 : U), p x₀ z = p x₀ 0 → z = 0 := by
    filter_upwards [closedBall_mem_nhds (0 : U) hδ] with z h
    rw [mem_closedBall, dist_zero_right] at h
    rw [hz]
    exact hs _ _ h
  have hm : Semiconj (p x₀) T.toEquiv g.toEquiv := by
    intro z
    rw [hp, hx]
    rfl
  obtain ⟨ε, hε⟩ := hg.expansive
  let A : ℕ × Bool → U →L[ℝ] U := fun i ↦
    if i.2 then T.toContinuousLinearMap ^ i.1 else T.symm.toContinuousLinearMap ^ i.1
  let F : ℕ × Bool → X → X := fun i ↦
    if i.2 then g.toEquiv^[i.1] else g.toEquiv.symm^[i.1]
  have ha (v : U) (hv : v ≠ 0) : ∃ i, 2 * ‖v‖ < ‖A i v‖ := by
    have hcp : Continuous (p x₀) := hc.comp (continuous_const.prodMk continuous_id)
    obtain ⟨n, h | h⟩ := escapes (fun t z ↦ map_smul T t z) hε hcp.continuousAt h₀ hm hv
    · refine ⟨(n, true), ?_⟩
      change _ < ‖(T.toContinuousLinearMap ^ n) v‖
      rw [clm_pow_iterate]
      exact h
    · refine ⟨(n, false), ?_⟩
      change _ < ‖(T.symm.toContinuousLinearMap ^ n) v‖
      rw [clm_pow_iterate]
      exact h
  have hf (i) : ContMDiff I I ∞ (F i) := by
    unfold F
    split
    · exact (show ContMDiff I I ∞ g.toEquiv from g.contMDiff).iterate _
    · exact (show ContMDiff I I ∞ g.toEquiv.symm from g.symm.contMDiff).iterate _
  have hact (i x z) : F i (p x z) = p (F i x) (A i z) := by
    unfold F A
    split
    · exact move_iterate hp _ _ _
    · exact move_iterate (move_symm hp) _ _ _
  choose K _ hK using fun i ↦ lipschitz_observation he hj hi (he.comp (hf i))
  obtain ⟨C, hC, H⟩ := uniform_escape A K ha
  apply disk_holder (a := fun _ : X ↦ fun z : U ↦ ‖z‖) continuous_snd.norm hd
    (fun _ _ ↦ dist_nonneg) (δ := δ) hzero hC
  have hu : ∀ᶠ z in 𝓝 (0 : U), C * ‖z‖ < δ :=
    (continuous_const.mul continuous_id.norm).continuousAt.eventually
      (gt_mem_nhds (by simpa using hδ))
  filter_upwards [hu] with z h x
  obtain ⟨i, h₁, h₂, h₃⟩ := H z
  refine ⟨F i x, A i z, ((A i).le_opNorm z).trans
    ((mul_le_mul_of_nonneg_right h₂ (norm_nonneg _)).trans h.le), h₁, ?_⟩
  unfold D
  rw [← hact]
  exact (hK i _ _).trans (mul_le_mul_of_nonneg_right h₃ dist_nonneg)

end SmoothDynamics.RankOne.Coarse
