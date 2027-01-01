/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.Escape
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
import SmoothDynamics.JacobianDistortion
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A Jacobian cannot vanish along a hyperbolic local product

A continuous nonnegative Jacobian satisfies a multiplicative equation
over the dynamics. First compare a regular periodic point to any point
on its local stable plaque, without dividing by a potentially zero
Jacobian. Use the inverse map on unstable plaques. The intersection
point gives a uniform comparison of nearby regular periodic points,
which extends to every nearby pair by density.
-/

@[expose] public section

open Function Filter Set Topology Finset

namespace SmoothDynamics.RankOne

variable {X : Type*}

/-- Jacobian equation iterated for a finite time. -/
theorem jacobian_iterate {g : X → X} {J d : X → ℝ}
    (h : ∀ x, J x = J (g x) * Real.exp (d x)) (x : X) (k : ℕ) :
    J x = J (g^[k] x) * Real.exp (∑ i ∈ range k, d (g^[i] x)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, Real.exp_add, iterate_succ_apply']
    calc
      J x = _ := ih
      _ = _ := by rw [h (g^[k] x)]; ring

variable [MetricSpace X]

/-- Distortion relative to a regular periodic point. The terminal
value is compared along multiples of its period. -/
theorem jacobian_on_plaque {g : X → X} {J d : X → ℝ}
    (h : ∀ x, J x = J (g x) * Real.exp (d x)) (hc : Continuous J)
    (hn : ∀ x, 0 ≤ J x) {p z : X} (hp : 0 < J p) {m : ℕ} (hm : 0 < m)
    (hper : IsPeriodicPt g m p)
    (ht : Tendsto (fun k : ℕ ↦ dist (g^[k] z) (g^[k] p)) atTop (𝓝 0))
    {L q : ℝ} (hl : 0 ≤ L) (hq : 0 ≤ q) (hq' : q < 1)
    (hd : ∀ k : ℕ, |d (g^[k] z) - d (g^[k] p)| ≤ L * q ^ k) :
    J z ≤ Real.exp (L / (1 - q)) * J p ∧ J p ≤ Real.exp (L / (1 - q)) * J z := by
  have hu : Tendsto (fun n : ℕ ↦ n * m) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_right n hm) tendsto_id
  have hz : Tendsto (fun n : ℕ ↦ g^[n * m] z) atTop (𝓝 p) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine (ht.comp hu).congr' (Eventually.of_forall fun n ↦ ?_)
    simp only [comp_apply, (hper.const_mul n).eq]
  have hj : Tendsto (fun n : ℕ ↦ J (g^[n * m] z)) atTop (𝓝 (J p)) :=
    (hc.tendsto p).comp hz
  let C := L / (1 - q)
  have hb (n : ℕ) : J z ≤ Real.exp C * J (g^[n * m] z) ∧
      J (g^[n * m] z) ≤ Real.exp C * J z := by
    let a (x : X) := ∑ i ∈ range (n * m), d (g^[i] x)
    have he : a p = 0 := by
      have h0 := jacobian_iterate h p (n * m)
      rw [(hper.const_mul n).eq] at h0
      apply (Real.exp_eq_one_iff _).mp
      exact mul_left_cancel₀ hp.ne' (h0.symm.trans (mul_one _).symm)
    have h1 : |a z - a p| ≤ C :=
      JacobianSample.variation (a := fun i ↦ d (g^[i] z)) (b := fun i ↦ d (g^[i] p))
        (k := n * m) (fun i _ ↦ hd i) hl hq hq'
    rw [he, sub_zero] at h1
    obtain ⟨h2, h3⟩ := abs_le.mp h1
    have heq : J z = J (g^[n * m] z) * Real.exp (a z) := jacobian_iterate h z _
    constructor
    · rw [heq, mul_comm]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h3) (hn _)
    · rw [heq, mul_left_comm, ← Real.exp_add]
      exact le_mul_of_one_le_right (hn _) (Real.one_le_exp_iff.mpr (neg_le_iff_add_nonneg'.mp h2))
  exact ⟨ge_of_tendsto (hj.const_mul _) (Eventually.of_forall fun n ↦ (hb n).1),
    le_of_tendsto hj (Eventually.of_forall fun n ↦ (hb n).2)⟩


/-- Uniform hyperbolic local product bounds. The map need not be
smooth in this metric definition. -/
def LocalProductBounds (g : Equiv.Perm X) (δ D q : ℝ) : Prop :=
  0 < δ ∧ 0 ≤ D ∧ 0 ≤ q ∧ q < 1 ∧ ∀ x y, dist x y < δ → ∃ z,
    (∀ k : ℕ, dist (g^[k] z) (g^[k] x) ≤ D * q ^ k) ∧
    (∀ k : ℕ, dist (g.symm^[k] z) (g.symm^[k] y) ≤ D * q ^ k)

private theorem dist_tendsto_zero {a : ℕ → ℝ} {D q : ℝ}
    (hq : 0 ≤ q) (hq' : q < 1) (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, a k ≤ D * q ^ k) :
    Tendsto a atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds _ ha hb
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').const_mul D

variable {g : Equiv.Perm X} {δ D q : ℝ} {d J : X → ℝ}

/-- Compare two nearby regular periodic points at the intersection
of a stable plaque with an unstable plaque. -/
theorem LocalProductBounds.compare (h : LocalProductBounds g δ D q)
    (hc : Continuous J) (hn : ∀ x, 0 ≤ J x)
    (he : ∀ x, J x = J (g x) * Real.exp (d x))
    {L : ℝ} (hl : 0 ≤ L) (hd : ∀ x y, |d x - d y| ≤ L * dist x y)
    {x y : X} (hx : 0 < J x) (hy : 0 < J y)
    {m n : ℕ} (hm : 0 < m) (hn' : 0 < n) (hp : IsPeriodicPt g m x)
    (hp' : IsPeriodicPt g n y) (hxy : dist x y < δ) :
    J x ≤ (Real.exp (L * D / (1 - q))) ^ 2 * J y := by
  obtain ⟨_, hD, hq, hq', hprod⟩ := h
  obtain ⟨z, hz, hw⟩ := hprod x y hxy
  have hL := mul_nonneg hl hD
  have h1 := jacobian_on_plaque he hc hn hx hm hp
    (dist_tendsto_zero hq hq' (fun _ ↦ dist_nonneg) hz) hL hq hq' (fun k ↦
      (hd _ _).trans ((mul_le_mul_of_nonneg_left (hz k) hl).trans_eq (mul_assoc _ _ _).symm))
  have hinv (u : X) : J u = J (g.symm u) * Real.exp (-d (g.symm u)) := by
    rw [he (g.symm u), g.apply_symm_apply, mul_assoc, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, mul_one]
  have hp'' : IsPeriodicPt g.symm n y := by
    have ht := g.leftInverse_symm.iterate n y
    rw [hp'.eq] at ht
    exact ht
  have h2 := jacobian_on_plaque hinv hc hn hy hn' hp''
    (dist_tendsto_zero hq hq' (fun _ ↦ dist_nonneg) hw) hL hq hq' (by
      intro k
      rw [neg_sub_neg, abs_sub_comm]
      have hb := hw (k + 1)
      rw [iterate_succ_apply', iterate_succ_apply', pow_succ, ← mul_assoc] at hb
      rw [mul_assoc]
      exact (hd _ _).trans (mul_le_mul_of_nonneg_left
        (hb.trans (mul_le_of_le_one_right (by positivity) hq'.le)) hl))
  rw [sq, mul_assoc]
  exact h1.2.trans (mul_le_mul_of_nonneg_left h2.1 (Real.exp_pos _).le)


/-- In the presence of dense periodic points, a continuous Jacobian
satisfying the equation and positive on a dense set is positive at
every point. This is the distortion argument in Lemma 2.7. -/
theorem LocalProductBounds.positive [PreconnectedSpace X] (h : LocalProductBounds g δ D q)
    (hc : Continuous J) (hn : ∀ x, 0 ≤ J x)
    (he : ∀ x, J x = J (g x) * Real.exp (d x))
    {L : ℝ} (hl : 0 ≤ L) (hd : ∀ x y, |d x - d y| ≤ L * dist x y)
    (hp : Dense {x | ∃ m : ℕ, 0 < m ∧ IsPeriodicPt g m x})
    (hj : Dense {x | 0 < J x}) (x : X) : 0 < J x := by
  let C := (Real.exp (L * D / (1 - q))) ^ 2
  let U := {x | 0 < J x}
  have ho : IsOpen U := isOpen_lt continuous_const hc
  have hr := hj.inter_of_isOpen_left hp ho
  let R := {w : X × X | δ ≤ dist w.1 w.2} ∪ {w | J w.1 ≤ C * J w.2}
  have hR : IsClosed R :=
    (isClosed_le continuous_const continuous_dist).union
      (isClosed_le (hc.comp continuous_fst) (continuous_const.mul (hc.comp continuous_snd)))
  have hall (u v : X) (huv : dist u v < δ) : J u ≤ C * J v := by
    have hm : (u, v) ∈ R := by
      apply closure_minimal _ hR (hr.prod hr (u, v))
      rintro ⟨a, b⟩ ⟨⟨ha, m, hm, hpa⟩, ⟨hb, n, hn', hpb⟩⟩
      rcases le_or_gt δ (dist a b) with hab | hab
      · exact Or.inl hab
      exact Or.inr (h.compare hc hn he hl hd ha hb hm hn' hpa hpb hab)
    exact hm.resolve_left (not_le.mpr huv)
  have hu : IsClopen U := by
    refine ⟨isOpen_compl_iff.mp (Metric.isOpen_iff.mpr ?_), ho⟩
    intro v hv
    have hz : J v = 0 := le_antisymm (not_lt.mp hv) (hn v)
    refine ⟨δ, h.1, fun u hu' ↦ ?_⟩
    have hh := hall u v (Metric.mem_ball.mp hu')
    rw [hz, mul_zero] at hh
    exact not_lt.mpr hh
  obtain ⟨w, hw, _⟩ := hj.inter_nhds_nonempty (univ_mem : univ ∈ 𝓝 x)
  change x ∈ U
  rw [hu.eq_univ ⟨w, hw⟩]
  trivial

end SmoothDynamics.RankOne
