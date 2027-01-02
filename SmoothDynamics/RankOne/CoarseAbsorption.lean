/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarseHolder
public import SmoothDynamics.RankOne.PeriodicRetraction
import Mathlib.Tactic.Positivity

/-!
# From a periodic contraction equation near zero to a uniform germ

Choose one scale for the source, its contraction, and the image of the
unknown Hölder map. A period-dependent smooth neighborhood of each
origin is enough. No derivative bound on the unknown map is used.
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped ContDiff

namespace SmoothDynamics.RankOne.Coarse

private theorem common_bounds (A B : ℕ → ℝ) :
    ∃ L : ℕ → ℝ, ∀ r j, j ≤ r → A j ≤ L r ∧ B j ≤ L r := by
  let f (i : ℕ) := |A i| + |B i|
  refine ⟨fun r ↦ ∑ i ∈ Finset.range (r + 1), f i, fun r j hj ↦ ?_⟩
  have h : f j ≤ ∑ i ∈ Finset.range (r + 1), f i :=
    Finset.single_le_sum (f := f) (fun i _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  exact ⟨(le_abs_self _).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans h),
    (le_abs_self _).trans ((le_add_of_nonneg_left (abs_nonneg _)).trans h)⟩

variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {v b c : X → E → E}

/-- Local form of the periodic absorption theorem. The radius in the
centers' smoothness hypothesis may depend on the center. The same
contraction constant works at every periodic center. -/
theorem HolderGerm.absorb (hv : HolderGerm v) {d : Set X} (hd : Dense d) {σ : d → d}
    (hp : ∀ x, ∃ p : ℕ, 0 < p ∧ σ^[p] x = x)
    (hg : ∀ x : d, ContDiffAt ℝ ∞ (v x.val) 0)
    (hb : Germ b) (hc : Germ c) {q : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (hder : ∀ᶠ z in 𝓝 (0 : E), ∀ x, ‖fderiv ℝ (c x) z‖ ≤ q)
    (he : ∀ᶠ z in 𝓝 (0 : E), ∀ x : d, v x.val z = b x.val (v (σ x).val (c x.val z))) :
    Germ v := by
  let := FiniteDimensional.proper ℝ E
  obtain ⟨R, H, θ, hR, hH, hθ, hθ1, hhold⟩ := hv.holder
  obtain ⟨r, hr⟩ := hc.disk
  obtain ⟨s, hs⟩ := hb.disk
  have hs' : ∀ᶠ w in 𝓝 (0 : E), w ∈ ball 0 s := ball_mem_nhds _ hs.pos
  have hdom := hv.joint.and (hder.and (he.and (hc.small (hv.small hs'))))
  obtain ⟨u, hu, hu'⟩ := Metric.mem_nhds_iff.mp hdom
  let a := min u (min R r)
  have ha : 0 < a := lt_min hu (lt_min hR hr.pos)
  have h₀ (z) (hz : z ∈ ball (0 : E) 1) := hu' (dilate_mem ha (min_le_left _ _) hz)
  have haR : a ≤ R := (min_le_right _ _).trans (min_le_left _ _)
  have har : a ≤ r := (min_le_right _ _).trans (min_le_right _ _)
  let w := fun x z ↦ v x (a • z)
  let f := rescaled c a
  have hf : OnDisk f 1 := (hr.source ha har).target a⁻¹
  obtain ⟨A, hA⟩ := hf.constants
  obtain ⟨B, hB⟩ := hs.constants
  obtain ⟨L, hL⟩ := common_bounds A B
  have heq (x : d) (z : E) : w (σ x).val (f x.val z) = v (σ x).val (c x.val (a • z)) := by
    simp only [w, f, rescaled, smul_inv_smul₀ ha.ne']
  have hmem (x : d) (z) (hz : z ∈ ball (0 : E) 1) : w (σ x).val (f x.val z) ∈ ball 0 s := by
    rw [heq]
    exact (h₀ z hz).2.2.2 x.val (σ x).val
  have hdense : ∃ C, DensePlaques w d (ball 0 1) C := by
    refine dense_from_center_germs (b := fun x : d ↦ b x.val) (c := fun x : d ↦ f x.val)
      (M := B 1) (L := L) (H := H * a ^ θ) hd hp ?_ ?_ hq hq1 hθ hθ1 (by positivity)
      (fun x ↦ hf.zero x.val) (fun x ↦ hf.smooth x.val) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro x z hz
      exact ((h₀ z hz).1 x).comp (g := uncurry v) (f := fun p : X × E ↦ (p.1, a • p.2))
        (continuousAt_fst.prodMk (continuousAt_const.smul continuousAt_snd))
    · intro x
      have hvg : ContDiffAt ℝ ∞ (v x.val) (a • (0 : E)) := by rw [smul_zero]; exact hg x
      exact hvg.comp 0 (contDiffAt_const.smul contDiffAt_id)
    · intro x z hz
      dsimp only [f]
      rw [rescaled_derivative ha]
      exact (h₀ z hz).2.1 x.val
    · exact fun x z hz ↦ hs.smooth _ _ (hmem x z hz)
    · intro x z hz
      rw [← norm_iteratedFDeriv_one]
      exact hB _ _ (hmem x z hz) 1 one_pos
    · exact fun x z hz m j hj hm ↦ (hA x.val z hz j hj).trans (hL m j hm).1
    · exact fun x z hz m j hj hm ↦ (hB _ _ (hmem x z hz) j hj).trans (hL m j hm).2
    · intro x z hz y hy
      apply (hhold x.val _ (dilate_mem ha haR hy) _ (dilate_mem ha haR hz)).trans
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg ha.le, Real.mul_rpow ha.le (norm_nonneg _),
        mul_assoc]
    · intro x z hz
      change w x.val z = b x.val (w (σ x).val (f x.val z))
      rw [heq]
      exact (h₀ z hz).2.2.1 x
  obtain ⟨C, hC⟩ := hdense
  exact Germ.unscale ha (Germ.of_dense one_pos hC (fun x ↦ by simp [hv.zero]))


end SmoothDynamics.RankOne.Coarse
