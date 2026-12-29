import TheoremBBridge.SlopePast

/-!
# Tube control at a typical fast rate

Uniform backward contraction at rate τ is used only for bounded
distortion and the finite prefix. The rate t of the intrinsic ball
can be any positive number below the backward Lyapunov rate a.
-/

open Set Filter InvariantGraphs SmoothDynamics.GrowthTransport
open scoped Topology

namespace LedrappierYoung.StrongArc.ArcMap

variable {X : Type} [MetricSpace X] {f : X ≃ X} {x : X} {arc : X → ℝ → X}
    {τ t a s : ℝ} {u : X → ℝ} (C : ArcMap f arc τ u)

/-- A radial estimate with the past product at the original point. -/
theorem radial (hu : ∀ z, 1 ≤ u z) (x : X) (hs : |s| ≤ C.r) (n : ℕ) :
    dist (f.symm^[n] x) (f.symm^[n] (arc x s)) ≤
      C.B * C.potential C.r * C.r / pastProduct f u n x := by
  let y := f.symm^[n] x
  let U := fun k => ∏ i ∈ Finset.range k, u (f^[i] y)
  have hpos : ∀ z, 0 < u z := fun z => one_pos.trans_le (hu z)
  have hU : U 0 = 1 := Finset.prod_range_zero _
  have hsuc (k : ℕ) : U (k+1) = U k * u (f^[k] y) := Finset.prod_range_succ _ k
  have P : Products f y u u U U := ⟨hu, hpos, fun _ => le_rfl, hU, hU, hsuc, hsuc⟩
  have hl : Function.LeftInverse (⇑f) (⇑f.symm) := f.apply_symm_apply
  have he : f^[n] y = x := hl.iterate n x
  have H := P.past_eq 0 n
  rw [zero_add, hU, one_mul, he] at H
  have hd := C.orbit_dist P (Nat.zero_le n) hs
  rw [Function.iterate_zero_apply, Function.iterate_zero_apply, he, hU, ← H, ← mul_div_assoc,
    mul_one] at hd
  exact hd.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hs (zero_le_one.trans C.first_le)) (pastProduct_pos f hpos n x).le)

theorem tube (hu : ∀ z, 1 ≤ u z) (ht : 0 < t) (hta : t < a)
    (hx : HasRate (fun n => pastProduct f u n x) a)
    (hs : |s| ≤ C.r) (R : ℝ) (hR : 0 < R) :
    ∀ᶠ z in 𝓝[Icc (-C.r) C.r] s, arc x z ∈ Tube f t R (arc x s) := by
  let K := C.B * C.potential C.r * C.r
  have hk : 0 < K := mul_pos (one_pos.trans_le C.first_le) C.hr
  have hh := (tendsto_const_nhds (x := 2 * K)).mul
    (((hasRate_exp t).div hx).tendsto_zero (sub_neg.mpr hta))
  rw [mul_zero] at hh
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hh.eventually_lt_const hR)
  have hl : ContinuousAt (fun z => C.B * dist s z) s :=
    (continuous_const.mul (continuous_const.dist continuous_id)).continuousAt
  have hh' : ∀ᶠ z in 𝓝 s, C.B * dist s z < R * Real.exp (-t * N) :=
    hl.eventually (gt_mem_nhds (by simpa using mul_pos hR (Real.exp_pos (-t * N))))
  filter_upwards [self_mem_nhdsWithin, hh'.filter_mono nhdsWithin_le_nhds] with z hz hdz n
  rcases le_total N n with hn | hn
  · have h₁ := C.radial hu x hs n
    have h₂ := C.radial hu x (abs_le.mpr hz) n
    refine (dist_triangle_left _ _ _).trans ((add_le_add h₁ h₂).trans ?_)
    rw [← two_mul, neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    exact le_trans (le_of_eq (show 2 * (K / pastProduct f u n x) * Real.exp (t * n) =
      2 * K * (Real.exp (t * n) / pastProduct f u n x) by ring)) (hN n hn).le
  · have hτ := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr C.ht.le) (Nat.cast_nonneg n))
    exact ((C.backward_dist x hs (abs_le.mpr hz) n).trans
      (mul_le_of_le_one_right (mul_nonneg C.pos.le dist_nonneg) hτ)).trans (hdz.le.trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr hn) (neg_nonpos.mpr ht.le))) hR.le))

theorem mem_ball_at (hu : ∀ z, 1 ≤ u z) (ht : 0 < t) (hta : t < a)
    (hx : HasRate (fun n => pastProduct f u n x) a)
    (hs : |s| ≤ C.r) {r : ℝ} (hr : C.B * |s| < r) :
    arc x s ∈ leafBall f t r x := by
  have hp : MapsTo (fun a => a*s) (Icc (0 : ℝ) 1) (Icc (-C.r) C.r) := by
    intro a ha
    apply abs_le.mp
    rw [abs_mul, abs_of_nonneg ha.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha.2).trans hs
  refine ⟨fun a => arc x (a*s), by simp only [zero_mul, C.origin], by simp only [one_mul],
    ⟨_, mul_nonneg C.pos.le (abs_nonneg _), hr, fun a ha b hb => ?_⟩,
    fun a ha R hR => ?_⟩
  · refine (C.lip x _ _ (abs_le.mpr (hp ha)) (abs_le.mpr (hp hb))).trans_eq ?_
    rw [Real.dist_eq, ← sub_mul, abs_mul, mul_comm |a-b|, Real.dist_eq, mul_assoc]
  · have h : ContinuousWithinAt (fun b => b*s) (Icc (0 : ℝ) 1) a :=
      (continuous_id.mul continuous_const).continuousWithinAt
    exact (h.tendsto_nhdsWithin hp).eventually
      (C.tube hu ht hta hx (abs_le.mpr (hp ha)) R hR)

end LedrappierYoung.StrongArc.ArcMap
