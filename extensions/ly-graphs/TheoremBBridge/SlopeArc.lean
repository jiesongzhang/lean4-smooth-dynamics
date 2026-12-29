import TheoremBBridge.SlopeProducts

/-!
# A local parameter on the strong arcs

Only one backward step is prescribed. The tube continuity of a
short arc and its intrinsic ball membership follow from uniform
contraction of the backward parameter.
-/

open Filter Set InvariantGraphs
open scoped Topology

namespace LedrappierYoung.StrongArc

variable {X : Type} [MetricSpace X] {f : X ≃ X} {x : X} {arc : X → ℝ → X}
    {t : ℝ} {u : X → ℝ} {s z : ℝ}

/-- Local embedded arcs with a contracted inverse coordinate and a one-step
distortion estimate relative to the expansion at the base point. -/
structure ArcMap (f : X ≃ X) (arc : X → ℝ → X) (t : ℝ) (u : X → ℝ) where
  r : ℝ
  B : ℝ
  H : ℝ
  hr : 0 < r
  hB : 1 ≤ B
  hH : 0 ≤ H
  ht : 0 < t
  origin : ∀ x, arc x 0 = x
  embedded : ∀ x, InjOn (arc x) (Icc (-r) r)
  lip : ∀ x s z, |s| ≤ r → |z| ≤ r → dist (arc x s) (arc x z) ≤ B * dist s z
  back : X → ℝ → ℝ
  zero : ∀ x, back x 0 = 0
  inverse : ∀ x s, |s| ≤ r → f.symm (arc x s) = arc (f.symm x) (back x s)
  contract : ∀ x s z, |s| ≤ r → |z| ≤ r →
    dist (back x s) (back x z) ≤ Real.exp (-t) * dist s z
  distortion : ∀ x s, |s| ≤ r →
    u (f.symm x) * |back x s| ≤ Real.exp (H * |s|) * |s| ∧
    |s| ≤ Real.exp (H * |s|) * (u (f.symm x) * |back x s|)

namespace ArcMap

variable (C : ArcMap f arc t u)

theorem pos : 0 < C.B := zero_lt_one.trans_le C.hB

include C in
theorem contraction : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos C.ht)

theorem back_le (x : X) (hs : |s| ≤ C.r) : |C.back x s| ≤ Real.exp (-t) * |s| := by
  simpa only [C.zero, Real.dist_eq, sub_zero] using
    C.contract x s 0 hs ((abs_zero.le).trans C.hr.le)

theorem back_small (x : X) (hs : |s| ≤ C.r) : |C.back x s| ≤ C.r :=
  ((C.back_le x hs).trans (mul_le_of_le_one_left (abs_nonneg _) C.contraction.le)).trans hs

theorem backward_dist (x : X) (hs : |s| ≤ C.r) (hz : |z| ≤ C.r) (n : ℕ) :
    dist (f.symm^[n] (arc x s)) (f.symm^[n] (arc x z)) ≤
      C.B * dist s z * Real.exp (-t * n) := by
  induction n generalizing x s z with
  | zero => simpa using C.lip x s z hs hz
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, C.inverse _ _ hs,
      C.inverse _ _ hz, Nat.cast_succ, mul_add, mul_one, Real.exp_add]
    refine (ih _ (C.back_small x hs) (C.back_small x hz)).trans ?_
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (C.contract x s z hs hz) C.pos.le)
      (Real.exp_pos (-t * n)).le
    exact h.trans_eq (by ring)

/-- The path is continuous for the stronger leaf topology in the
definition of the intrinsic ball. -/
theorem mem_ball (x : X) (hs : |s| ≤ C.r) {r : ℝ} (hr : C.B * |s| < r) :
    arc x s ∈ leafBall f t r x := by
  have hp (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) : |a*s| ≤ C.r := by
    rw [abs_mul, abs_of_nonneg ha.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha.2).trans hs
  have he (a b : ℝ) : dist (a*s) (b*s) = |s| * dist a b := by
    rw [Real.dist_eq, ← sub_mul, abs_mul, mul_comm, Real.dist_eq]
  refine ⟨fun a => arc x (a*s), by simp only [zero_mul, C.origin], by simp only [one_mul],
    ⟨_, mul_nonneg C.pos.le (abs_nonneg _), hr, fun a ha b hb => ?_⟩,
    fun a ha R hR => ?_⟩
  · exact (C.lip x _ _ (hp a ha) (hp b hb)).trans_eq (by rw [he, mul_assoc])
  · have h : ContinuousAt (fun b => C.B * dist (a*s) (b*s)) a :=
      (continuous_const.mul (continuous_const.dist (continuous_id.mul continuous_const))).continuousAt
    have hh : ∀ᶠ b in 𝓝 a, C.B * dist (a*s) (b*s) < R :=
      h.eventually (gt_mem_nhds (by simpa using hR))
    filter_upwards [self_mem_nhdsWithin, hh.filter_mono nhdsWithin_le_nhds] with b hb hbr n
    exact (C.backward_dist x (hp a ha) (hp b hb) n).trans
      (mul_le_mul_of_nonneg_right hbr.le (Real.exp_pos _).le)

/-- The arc at this origin parametrizes every sufficiently short
intrinsic displacement, with a uniform bound on the parameter. -/
def Covers (x : X) : Prop :=
  ∃ δ > (0 : ℝ), ∀ r : ℝ, 0 < r → r ≤ δ → ∀ y ∈ leafBall f t r x,
    ∃ s : ℝ, |s| ≤ C.B * r ∧ arc x s = y

/-- Pull a terminal parameter back through n inverse arc maps. -/
noncomputable def pull (x : X) : ℕ → ℝ → ℝ
  | 0 => id
  | n+1 => pull x n ∘ C.back (f^[n+1] x)

theorem pull_zero (x : X) (n : ℕ) : C.pull x n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pull, Function.comp_apply, C.zero, ih]

theorem pull_small (x : X) (n : ℕ) (hs : |s| ≤ C.r) : |C.pull x n s| ≤ C.r := by
  induction n generalizing s with
  | zero => exact hs
  | succ n ih => exact ih (C.back_small _ hs)

theorem pull_cont (x : X) (n : ℕ) : ContinuousOn (C.pull x n) (Icc (-C.r) C.r) := by
  induction n with
  | zero => exact continuousOn_id
  | succ n ih =>
    have hl : LipschitzOnWith ⟨Real.exp (-t), (Real.exp_pos _).le⟩ (C.back (f^[n+1] x))
        (Icc (-C.r) C.r) :=
      LipschitzOnWith.of_dist_le_mul fun a ha b hb => C.contract _ a b (abs_le.mpr ha) (abs_le.mpr hb)
    exact ih.comp hl.continuousOn (fun _ ha => abs_le.mp (C.back_small _ (abs_le.mpr ha)))

theorem pull_arc (x : X) (n : ℕ) (hs : |s| ≤ C.r) :
    f.symm^[n] (arc (f^[n] x) s) = arc x (C.pull x n s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [pull, Function.comp_apply, Function.iterate_succ_apply, C.inverse _ _ hs]
    have hh := ih (C.back_small (f^[n+1] x) hs)
    rw [Function.iterate_succ_apply', Equiv.symm_apply_apply]
    rw [Function.iterate_succ_apply'] at hh
    exact hh

theorem pull_inj (x : X) (n : ℕ) : InjOn (C.pull x n) (Icc (-C.r) C.r) := by
  intro a ha b hb he
  apply C.embedded (f^[n] x) ha hb
  apply (f.symm.injective.iterate n)
  rw [C.pull_arc x n (abs_le.mpr ha), C.pull_arc x n (abs_le.mpr hb), he]

end ArcMap

end LedrappierYoung.StrongArc
