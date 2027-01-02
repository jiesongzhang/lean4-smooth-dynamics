/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarseLeafHolder
public import SmoothDynamics.RankOne.CoarsePeriodicProduct
public import SmoothDynamics.RankOne.CoarsePeriodicModel
public import SmoothDynamics.RankOne.CoarseOrbitModulus
import Mathlib.Tactic.Positivity

/-!
# Intrinsic regularity of a marked stable atlas

We use one smooth embedding of the realization and the logarithmic
product law on the model. No metric or differentiable structure on the
lattice quotient is needed.
-/

@[expose] public section

open Bundle Function Metric Filter Topology Set
open scoped Bundle ContDiff Manifold

namespace SmoothDynamics.RankOne.Coarse

open HomogeneousSpace

variable {X J W Z : Type*} [MetricSpace X] [CompactSpace X]
    [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {p : X → J → X} {e : X → W} {Q : X → Z → X}

/-- Recover both inequalities on the smooth coordinates using only
the two metric estimates on the observed model leaf. -/
theorem marking_of_chords (P : ObservedLeaves (fun x ↦ e ∘ p x))
    (κ : X → Z ≃ₜ J) (hz : ∀ x, κ x 0 = 0)
    (hc : Continuous (fun a : X × Z ↦ κ a.1 a.2))
    (hc' : Continuous (fun a : X × J ↦ (κ a.1).symm a.2))
    (hk : ∀ x z, p x (κ x z) = Q x z)
    {θ : ℝ} (ht : 0 < θ) (ht' : θ < 1)
    (hf : BoundedHolder (fun x ↦ e ∘ Q x) θ)
    (hb : ∀ r : ℝ, 0 < r → ∃ L : ℝ, 0 < L ∧ ∀ x, ∀ u : Z, ‖u‖ ≤ r → ∀ w : Z,
      ‖w‖ ≤ r → ‖u - w‖ ≤ L * ‖e (Q x u) - e (Q x w)‖ ^ θ) :
    ∃ K : Marking X Z J, K.chart = κ := by
  let := FiniteDimensional.proper ℝ J
  let := FiniteDimensional.proper ℝ Z
  refine ⟨⟨κ, hz, hc, hc', θ, ht, ht', ?_, ?_⟩, rfl⟩
  · intro r hr
    obtain ⟨L, hL, h⟩ := hf r hr
    obtain ⟨R, hR⟩ := (isCompact_univ.prod (isCompact_closedBall (0 : Z) r))
      |>.exists_bound_of_continuousOn hc.continuousOn
    obtain ⟨C, hC, hq⟩ := lower_chord P.joint P.diff P.derivative P.immersion P.injective R
    have hm (x : X) (u : Z) (hu : ‖u‖ ≤ r) : ‖κ x u‖ ≤ R :=
      hR (x, u) ⟨mem_univ _, by rwa [mem_closedBall, dist_zero_right]⟩
    refine ⟨C * L, mul_pos hC hL, fun x u hu v hv ↦ ?_⟩
    have ha := hq x _ (hm x u hu) _ (hm x v hv)
    simp only [comp_apply, hk] at ha
    rw [mul_assoc]
    exact ha.trans (mul_le_mul_of_nonneg_left (h x u hu v hv) hC.le)
  · intro r hr
    obtain ⟨C, hC, hP⟩ := P.lipschitz r hr
    obtain ⟨R, hR⟩ := (isCompact_univ.prod (isCompact_closedBall (0 : J) r))
      |>.exists_bound_of_continuousOn hc'.continuousOn
    have hm (x : X) (u : J) (hu : ‖u‖ ≤ r) : ‖(κ x).symm u‖ ≤ |R| + 1 :=
      (hR (x, u) ⟨mem_univ _, by rwa [mem_closedBall, dist_zero_right]⟩).trans
        ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
    obtain ⟨L, hL, h⟩ := hb (|R| + 1) (by positivity)
    refine ⟨L * C ^ θ, by positivity, fun x u hu v hv ↦ ?_⟩
    have ha := h x _ (hm x u hu) _ (hm x v hv)
    have heq (w) : Q x ((κ x).symm w) = p x w := by
      rw [← hk, Homeomorph.apply_symm_apply]
    rw [heq, heq] at ha
    have h₁ := hP x u hu v hv
    rw [Real.rpow_one] at h₁
    have h₂ := Real.rpow_le_rpow (norm_nonneg _) h₁ ht.le
    rw [Real.mul_rpow hC.le (norm_nonneg _)] at h₂
    rw [mul_assoc]
    exact ha.trans (mul_le_mul_of_nonneg_left h₂ hL.le)

variable {U G E H : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [ChartedSpace H X] [IsManifold I ∞ X] [RiemannianBundle (fun x : X ↦ TangentSpace I x)]
    [FiniteDimensional ℝ W] {g : X ≃ₘ⟮I, I⟯ X}

/-- Construct the marking from the stable orbit test and a topological
conjugacy, using smoothness only on the realization and in the product law. -/
theorem intrinsic_marking (hg : IsAnosov I g)
    (he : ContMDiff I 𝓘(ℝ, W) ∞ e) (hj : Injective e)
    (hi : ∀ x, Injective (mfderiv I 𝓘(ℝ, W) e x))
    (P : StableAtlas g.toEquiv p) (hp : ObservedLeaves (fun x ↦ e ∘ p x))
    (Λ : Subgroup G) [DiscreteTopology Λ] (m : (G ⧸ Λ) ≃ₜ X)
    (expY : U ≃ₜ G) (h₀ : expY 0 = 1) (hinv : ∀ v, expY (-v) = (expY v)⁻¹)
    (hm : ContDiff ℝ ∞ (fun a : U × U ↦ expY.symm (expY a.1 * expY a.2)))
    (T : U ≃L[ℝ] U) (ρ : G ≃* G) (hT : Semiconj expY T ρ)
    (hρ : ∀ y, m (QuotientGroup.mk (ρ y)) = g.toEquiv (m (QuotientGroup.mk y)))
    {i : Z →L[ℝ] U} (hι : Injective i) (hQ : ∀ x z, Q x z =
      (markedTranslations Λ m).act (expY (i z)) x) (S : StableAtlas g.toEquiv Q) :
    ∃ K : Marking X Z J, ∀ x z, p x (K.chart x z) = Q x z := by
  let := FiniteDimensional.proper ℝ J
  let := FiniteDimensional.proper ℝ Z
  let R := markedTranslations Λ m
  let q := fun x v ↦ R.act (expY v) x
  have hc : Continuous (uncurry q) := m.continuous.comp
    ((expY.continuous.comp continuous_snd).inv.smul (m.symm.continuous.comp continuous_fst))
  have hz (x) : q x 0 = x := by simp only [q, h₀, R.one]
  have ha (x z) : g.toEquiv (q x z) = q (g.toEquiv x) (T z) := by
    unfold q
    rw [hT z]
    exact marked_orbit_action Λ m ρ hρ _ _
  obtain ⟨V, hV, hsep⟩ := uniform_orbit_injective R (marked_orbit_local Λ m)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp
    (expY.continuous.continuousAt (show V ∈ 𝓝 (expY 0) by rw [h₀]; exact hV))
  have hs (x) (v : U) (hv : ‖v‖ ≤ δ / 2) (h : q x v = x) : v = 0 := by
    have hv' : v ∈ ball (0 : U) δ := by
      rw [mem_ball, dist_zero_right]
      exact hv.trans_lt (half_lt_self hδ)
    exact expY.injective (hsep x (hsub hv') (hsub (mem_ball_self hδ)) (h.trans (hz x).symm))
  let x₀ := m (QuotientGroup.mk (1 : G))
  have hx : g.toEquiv x₀ = x₀ := by
    unfold x₀
    rw [← hρ, map_one]
  have h₁ := holder_displacement hg he hi hc hz ha (half_pos hδ)
  have h₂ := inverse_holder_displacement hg he hi hj hc hz ha (half_pos hδ) hs x₀ hx
  obtain ⟨θ, ⟨ht, ht', _⟩, ⟨C, hC, h⟩, D, _, h'⟩ :=
    ((small_exponents one_pos).and (h₁.and h₂)).exists
  obtain ⟨hf, hb⟩ := holder_on_orbit R expY h₀ hinv hm hι hQ S.joint S.inject
    he.continuous hj ht (half_pos hδ) (show 0 < max C D from lt_max_of_lt_left hC)
    (fun x v hv ↦ (h x v hv).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (norm_nonneg _) _)))
    (fun x v hv ↦ (h' x v hv).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg dist_nonneg _)))
  obtain ⟨κ, hκ, hκ₁, hκ₂, hk⟩ := S.charts P
  obtain ⟨K, hK⟩ := marking_of_chords hp κ hκ hκ₁ hκ₂ hk ht ht' hf hb
  exact ⟨K, by rw [hK]; exact hk⟩

end SmoothDynamics.RankOne.Coarse
