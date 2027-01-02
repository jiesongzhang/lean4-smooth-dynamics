/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarseModulus
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Small displacements of a marked action

A nonzero vector in the linear model has an unbounded orbit. After
normalization, compactness gives a uniform bound on the cost of finding
an element doubling its norm. This controls the inverse marking without
a smooth structure on the quotient.
-/

@[expose] public section

open Function Metric Filter Topology Set Multiplicative
open scoped ContDiff Manifold

namespace SmoothDynamics.RankOne.Coarse

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {X : Type*} [MetricSpace X]

/-- A marked map separating the origin locally transfers expansivity
to escape of every nonzero model vector. -/
theorem escapes {T : Equiv.Perm U} (hT : ∀ t : ℝ, ∀ v, T (t • v) = t • T v)
    {F : Equiv.Perm X} {ε : ℝ} (he : ExpansiveAt F ε)
    {p : U → X} (hc : ContinuousAt p 0)
    (hi : ∀ᶠ z in 𝓝 (0 : U), p z = p 0 → z = 0) (hp : Semiconj p T F)
    {v : U} (hv : v ≠ 0) :
    ∃ n : ℕ, 2 * ‖v‖ < ‖T^[n] v‖ ∨ 2 * ‖v‖ < ‖T.symm^[n] v‖ := by
  by_contra! hb
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp
    (hi.and (hc.eventually (ball_mem_nhds (p 0) he.1)))
  have hv' := norm_pos_iff.mpr hv
  let t := r / (4 * ‖v‖)
  have ht : 0 < t := by unfold t; positivity
  have hsmall (z : U) (hz : ‖z‖ ≤ 2 * ‖v‖) : t • z ∈ ball (0 : U) r := by
    rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.le]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hz ht.le)
    unfold t
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    linarith only [mul_pos hr hv']
  have step (S : U → U) (hS : ∀ a : ℝ, ∀ u, S (a • u) = a • S u)
      (G : X → X) (h : Semiconj p S G) (hB : ∀ n : ℕ, ‖S^[n] v‖ ≤ 2 * ‖v‖)
      (n : ℕ) : dist (G^[n] (p (t • v))) (G^[n] (p 0)) < ε := by
    have hz : S 0 = 0 := by simpa only [zero_smul] using hS 0 0
    have ht' : S^[n] (t • v) = t • S^[n] v := by
      induction n with
      | zero => rfl
      | succ n ih => rw [iterate_succ_apply', ih, hS, iterate_succ_apply']
    rw [← h.iterate_right n, ← h.iterate_right n, iterate_fixed hz, ht']
    exact (hs (hsmall _ (hB n))).2
  have hT' (a : ℝ) (u : U) : T.symm (a • u) = a • T.symm u := by
    apply T.injective
    rw [T.apply_symm_apply, hT, T.apply_symm_apply]
  have h := he.2 (p (t • v)) (p 0) (step T hT F hp (fun n ↦ (hb n).1))
    (step T.symm hT' F.symm (intertwines_inverse hp) (fun n ↦ (hb n).2))
  exact (smul_ne_zero ht.ne' hv) ((hs (hsmall v (by linarith only [hv']))).1 h)

variable [FiniteDimensional ℝ U]

/-- A finite bound suffices for all directions and for any given cost
function on the index set. The zero-dimensional case is included. -/
theorem uniform_escape {ι : Type*} [Nonempty ι] (T : ι → U →L[ℝ] U) (cost : ι → ℝ)
    (h : ∀ v : U, v ≠ 0 → ∃ i, 2 * ‖v‖ < ‖T i v‖) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : U, ∃ i, 2 * ‖v‖ ≤ ‖T i v‖ ∧ ‖T i‖ ≤ C ∧ cost i ≤ C := by
  let := FiniteDimensional.proper ℝ U
  let V (C : ℝ) := {v : U | ∃ i, 2 * ‖v‖ < ‖T i v‖ ∧ ‖T i‖ ≤ C ∧ cost i ≤ C}
  have ho (C) : IsOpen (V C) := by
    rw [isOpen_iff_mem_nhds]
    rintro v ⟨i, hv, ht, hc⟩
    have hl : Continuous (fun u : U ↦ 2 * ‖u‖) := continuous_const.mul continuous_id.norm
    filter_upwards [hl.continuousAt.eventually_lt (T i).continuous.norm.continuousAt hv]
      with u hu using ⟨i, hu, ht, hc⟩
  have hm : Monotone V := by
    rintro C D hCD v ⟨i, hv, ht, hc⟩
    exact ⟨i, hv, ht.trans hCD, hc.trans hCD⟩
  have hs : sphere (0 : U) 1 ⊆ ⋃ C, V C := by
    intro v hv
    rw [mem_sphere, dist_zero_right] at hv
    obtain ⟨i, hi⟩ := h v (norm_ne_zero_iff.mp (hv.trans_ne one_ne_zero))
    exact mem_iUnion.mpr ⟨max ‖T i‖ (cost i), i, hi, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨B, hB⟩ := (isCompact_sphere (0 : U) 1).elim_directed_cover V ho hs hm.directed_le
  obtain ⟨j⟩ := ‹Nonempty ι›
  let C := max (max B 1) (max ‖T j‖ (cost j))
  have hC : 1 ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨C, zero_lt_one.trans_le hC, fun v ↦ ?_⟩
  by_cases hv : v = 0
  · exact ⟨j, by simp [hv], (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  have hp := norm_pos_iff.mpr hv
  have hu : ‖v‖⁻¹ • v ∈ sphere (0 : U) 1 := by
    rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hp).le,
      inv_mul_cancel₀ hp.ne']
  obtain ⟨i, hi, h₁, h₂⟩ := hm
    (show B ≤ C from (le_max_left _ _).trans (le_max_left _ _)) (hB hu)
  rw [map_smul, norm_smul, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hp).le,
    mul_left_comm] at hi
  exact ⟨i, (lt_of_mul_lt_mul_left hi (inv_pos.mpr hp).le).le, h₁, h₂⟩

variable [CompactSpace X]

/-- Restrict doubling to a compact product of the base with a parameter disk. -/
theorem disk_holder {a b : X → U → ℝ} (ha : Continuous (uncurry a))
    (hb : Continuous (uncurry b)) (hb₀ : ∀ x z, 0 ≤ b x z)
    {δ : ℝ} (hδ : 0 < δ) (hz : ∀ x z, ‖z‖ ≤ δ → b x z = 0 → z = 0)
    {C : ℝ} (hc : 0 < C)
    (hd : ∀ᶠ z in 𝓝 (0 : U), ∀ x, ∃ y w, ‖w‖ ≤ δ ∧ 2 * a x z ≤ a y w ∧ b y w ≤ C * b x z) :
    ∀ᶠ θ : ℝ in 𝓝[>] 0, ∃ L : ℝ, 0 < L ∧ ∀ x z, ‖z‖ ≤ δ → a x z ≤ L * b x z ^ θ := by
  let := FiniteDimensional.proper ℝ U
  let S := closedBall (0 : U) δ
  letI : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let R : X × S → X × U := fun p ↦ (p.1, p.2.val)
  have hR : Continuous R := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp hd
  let V := {p : X × S | ‖p.2.val‖ < r}
  have ho : IsOpen V := isOpen_lt (continuous_subtype_val.comp continuous_snd).norm continuous_const
  have hv (p : X × S) (hp : (uncurry b ∘ R) p = 0) : p ∈ V := by
    have h : ‖p.2.val‖ ≤ δ := by simpa only [S, mem_closedBall, dist_zero_right] using p.2.2
    change ‖p.2.val‖ < r
    rw [hz p.1 p.2.val h hp, norm_zero]
    exact hr
  have hu (p : X × S) (hp : p ∈ V) :
      ∃ q, 2 * (uncurry a ∘ R) p ≤ (uncurry a ∘ R) q ∧
        (uncurry b ∘ R) q ≤ C * (uncurry b ∘ R) p := by
    obtain ⟨y, w, hw, h₁, h₂⟩ := hs (show p.2.val ∈ ball 0 r by
      rw [mem_ball, dist_zero_right]; exact hp) p.1
    exact ⟨(y, ⟨w, by simpa only [S, mem_closedBall, dist_zero_right] using hw⟩), h₁, h₂⟩
  filter_upwards [small_exponents hc] with θ ht
  obtain ⟨L, hL, H⟩ := holder_of_doubling (ha.comp hR) (hb.comp hR)
    (fun p ↦ hb₀ p.1 p.2.val) ho hv hc hu ht.1 ht.2.2
  refine ⟨L, hL, fun x z hz' ↦ H (x, ⟨z, ?_⟩)⟩
  simpa only [S, mem_closedBall, dist_zero_right] using hz'

end SmoothDynamics.RankOne.Coarse
