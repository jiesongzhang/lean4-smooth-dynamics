/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarseExtension
public import SmoothDynamics.RankOne.AnosovExpansive
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Hölder regularity of the marking

For pairs close to the diagonal one of two shifts at least doubles
the target chord. Choose a small exponent so that the corresponding
power of the source chord grows by at most two. A positive maximum
of the difference of these quantities is impossible.
-/

@[expose] public section

open Bundle Filter Function Set Topology Manifold Metric
open scoped Bundle ContDiff Manifold

namespace SmoothDynamics.RankOne.Coarse

/-- The fixed exponent version also works for two or more different
conjugacies with the same upper bound on the source expansion. -/
theorem holder_of_doubling {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {a b : X → ℝ} (ha : Continuous a) (hb : Continuous b)
    (hb₀ : ∀ x, 0 ≤ b x) {U : Set X} (ho : IsOpen U)
    (hu : ∀ x, b x = 0 → x ∈ U) {C : ℝ} (hc : 0 < C)
    (hd : ∀ x ∈ U, ∃ y, 2 * a x ≤ a y ∧ b y ≤ C * b x)
    {θ : ℝ} (ht : 0 < θ) (hθ : C ^ θ ≤ 2) :
    ∃ L : ℝ, 0 < L ∧ ∀ x, a x ≤ L * b x ^ θ := by
  have hp : Continuous (fun x ↦ b x ^ θ) := hb.rpow_const (fun _ ↦ Or.inr ht.le)
  have hn (x) (hx : x ∈ Uᶜ) : 0 < b x ^ θ :=
    Real.rpow_pos_of_pos (lt_of_le_of_ne (hb₀ x) fun h ↦ hx (hu x h.symm)) _
  obtain ⟨K, hK⟩ := ho.isClosed_compl.isCompact.exists_bound_of_continuousOn
    (ha.continuousOn.div hp.continuousOn (fun x hx ↦ (hn x hx).ne'))
  let L := |K| + 1
  have hL : 0 < L := by unfold L; positivity
  refine ⟨L, hL, fun x ↦ ?_⟩
  obtain ⟨z, _, hz⟩ := isCompact_univ.exists_isMaxOn ⟨x, mem_univ _⟩
    (ha.sub (continuous_const.mul hp : Continuous (fun y ↦ L * b y ^ θ))).continuousOn
  have hmax (y) : a y - L * b y ^ θ ≤ a z - L * b z ^ θ := hz (mem_univ y)
  suffices a z ≤ L * b z ^ θ by linarith only [this, hmax x]
  by_cases h : z ∈ U
  · obtain ⟨y, h₁, h₂⟩ := hd z h
    have hy : b y ^ θ ≤ 2 * b z ^ θ := by
      apply (Real.rpow_le_rpow (hb₀ y) h₂ ht.le).trans
      rw [Real.mul_rpow hc.le (hb₀ z)]
      exact mul_le_mul_of_nonneg_right hθ (Real.rpow_nonneg (hb₀ z) _)
    linarith only [h₁, hmax y, mul_le_mul_of_nonneg_left hy hL.le]
  · apply (div_le_iff₀ (hn z h)).mp
    have h' := hK z h
    rw [Real.norm_eq_abs] at h'
    exact (le_abs_self _).trans (h'.trans ((le_abs_self K).trans
      (le_add_of_nonneg_right zero_le_one)))

/-- An open range of small exponents works, so inverse homeomorphisms
can use a common exponent. -/
theorem small_exponents {C : ℝ} (hC : 0 < C) :
    ∀ᶠ θ : ℝ in 𝓝[>] 0, 0 < θ ∧ θ < 1 ∧ C ^ θ ≤ 2 := by
  have h : ContinuousAt (fun θ : ℝ ↦ C ^ θ) 0 :=
    continuousAt_const.rpow continuousAt_id (Or.inl hC.ne')
  have he : ∀ᶠ θ : ℝ in 𝓝 0, C ^ θ < 2 :=
    h.eventually_lt continuousAt_const (by simp)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one),
    he.filter_mono nhdsWithin_le_nhds] with θ h₀ h₁ h₂ using ⟨h₀, h₁, h₂.le⟩

variable {M E H W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {e : M → W}

theorem lipschitz_observation [FiniteDimensional ℝ W]
    (he : ContMDiff I 𝓘(ℝ, W) ∞ e) (hj : Injective e)
    (hi : ∀ x, Injective (mfderiv I 𝓘(ℝ, W) e x))
    {f : M → W} (hf : ContMDiff I 𝓘(ℝ, W) ∞ f) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y, dist (f x) (f y) ≤ C * dist (e x) (e y) := by
  let := FiniteDimensional.proper ℝ W
  obtain ⟨b, hb, h⟩ := extend_observation he hj hi hf
  obtain ⟨R, hR⟩ := isCompact_univ.exists_bound_of_continuousOn he.continuous.continuousOn
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : W) R).exists_bound_of_continuousOn
    (hb.continuous_fderiv (by simp)).continuousOn
  have hm (x : M) : e x ∈ closedBall (0 : W) R := by
    rw [mem_closedBall, dist_zero_right]
    exact hR x (mem_univ x)
  refine ⟨|C| + 1, by positivity, fun x y ↦ ?_⟩
  rw [← h x, ← h y, dist_eq_norm, dist_eq_norm]
  exact (convex_closedBall (0 : W) R).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ hb.differentiable (by simp) z)
    (fun z hz ↦ (hC z hz).trans ((le_abs_self _).trans
      (le_add_of_nonneg_right zero_le_one))) (hm y) (hm x)

variable {M' E' H' V : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [I'.Boundaryless] [MetricSpace M'] [CompactSpace M'] [ChartedSpace H' M']
    [IsManifold I' ∞ M'] [NormedAddCommGroup V] [NormedSpace ℝ V] {d : M' → V}
    [RiemannianBundle (fun x : M' ↦ TangentSpace I' x)]

/-- A continuous semiconjugacy from a smooth compact system to an
Anosov diffeomorphism is Hölder in smooth embedding coordinates.
The source need not be Anosov. -/
theorem holder_semiconj [FiniteDimensional ℝ W] (he : ContMDiff I 𝓘(ℝ, W) ∞ e)
    (hj : Injective e) (hi : ∀ x, Injective (mfderiv I 𝓘(ℝ, W) e x))
    (hd : ContMDiff I' 𝓘(ℝ, V) ∞ d) (hd' : ∀ x, Injective (mfderiv I' 𝓘(ℝ, V) d x))
    {f : M ≃ₘ⟮I, I⟯ M} {g : M' ≃ₘ⟮I', I'⟯ M'} (hg : IsAnosov I' g)
    {h : M → M'} (hc : Continuous h) (hh : Semiconj h f.toEquiv g.toEquiv) :
    ∀ᶠ θ : ℝ in 𝓝[>] 0, ∃ L : ℝ, 0 < L ∧ ∀ x y,
      dist (d (h x)) (d (h y)) ≤ L * dist (e x) (e y) ^ θ := by
  obtain ⟨n, δ, _, hδ, hl⟩ := hg.chord_doubling hd hd'
  have hf : ContMDiff I I ∞ f.toEquiv := f.contMDiff
  have hf' : ContMDiff I I ∞ f.toEquiv.symm := f.symm.contMDiff
  obtain ⟨A, hA, ha⟩ := lipschitz_observation he hj hi (he.comp (hf.iterate n))
  obtain ⟨B, _, hb⟩ := lipschitz_observation he hj hi (he.comp (hf'.iterate n))
  have hh' : Semiconj h f.toEquiv.symm g.toEquiv.symm := by
    intro x
    apply g.toEquiv.injective
    rw [← hh (f.toEquiv.symm x), Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  let a := fun p : M × M ↦ dist (d (h p.1)) (d (h p.2))
  let b := fun p : M × M ↦ dist (e p.1) (e p.2)
  let U := {p : M × M | dist (h p.1) (h p.2) < δ}
  have ho : IsOpen U := isOpen_lt
    ((hc.comp continuous_fst).dist (hc.comp continuous_snd)) continuous_const
  have hu : ∀ p, b p = 0 → p ∈ U := by
    rintro ⟨x, y⟩ hp
    obtain rfl := hj (dist_eq_zero.mp hp : e x = e y)
    exact (dist_self (h x)).trans_lt hδ
  have hC : 0 < max A B := lt_max_of_lt_left hA
  have hstep (p : M × M) (hp : p ∈ U) :
      ∃ q, 2 * a p ≤ a q ∧ b q ≤ max A B * b p := by
    obtain ⟨x, y⟩ := p
    have H := hl (h x) (h y) hp
    rw [← hh.iterate_right n x, ← hh.iterate_right n y,
      ← hh'.iterate_right n x, ← hh'.iterate_right n y] at H
    rcases le_max_iff.mp H with h₁ | h₂
    · exact ⟨(f.toEquiv^[n] x, f.toEquiv^[n] y), h₁, (ha x y).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)⟩
    · exact ⟨(f.toEquiv.symm^[n] x, f.toEquiv.symm^[n] y), h₂, (hb x y).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)⟩
  have h₁ : Continuous a := ((hd.continuous.comp hc).comp continuous_fst).dist
    ((hd.continuous.comp hc).comp continuous_snd)
  have h₂ : Continuous b := (he.continuous.comp continuous_fst).dist
    (he.continuous.comp continuous_snd)
  filter_upwards [small_exponents hC] with θ hθ
  obtain ⟨L, hL, H⟩ := holder_of_doubling h₁ h₂ (fun _ ↦ dist_nonneg) ho hu hC hstep hθ.1 hθ.2.2
  exact ⟨L, hL, fun x y ↦ H (x, y)⟩

end SmoothDynamics.RankOne.Coarse
