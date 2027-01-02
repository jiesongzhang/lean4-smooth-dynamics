module

public import Billiards.OpticsField

@[expose] public section

/-!
# Width-sensitive estimates for the real paired ODE

For two fields on the same window and the same horizontal initial data,
the discrepancy η gives O(η) slopes. Integrating the two components
separately gives errors O(rη) on the left and O(sη) on the right.
-/

noncomputable section

open Filter Topology Set

namespace Billiards.Optics

variable {F G : Pair → Pair → Pair} {α β : ℝ → Pair} {η : ℝ} {v : Window}

namespace Window.Solution

theorem difference (hα : v.Solution F α) (hβ : v.Solution G β)
    (hf : Controlled F) (hη : 0 ≤ η)
    (hfg : ∀ x y, box x y → ‖F x y - G x y‖ ≤ η) :
    ∀ t ∈ Ioo (-2:ℝ) 2, ‖α t - β t‖ ≤ η/64 := by
  have hbound : ∀ n : ℕ, ∀ t ∈ Ioo (-2:ℝ) 2,
      ‖α t - β t‖ ≤ η/64 + ((1:ℝ)/2)^n := by
    intro n
    induction n with
    | zero =>
      intro t ht
      have hb := (hβ.range t ht).1
      rw [norm_sub_rev] at hb
      rw [pow_zero]
      linarith [(hα.range t ht).1, norm_sub_le_norm_sub_add_norm_sub (α t) centers (β t)]
    | succ n ih =>
      let K := (1:ℝ)/1024 * (20*(η/64 + ((1:ℝ)/2)^n) + η)
      have hK : 0 ≤ K := by unfold K; positivity
      have hd (t : ℝ) (ht : t ∈ Ioo (-2:ℝ) 2) :
          HasDerivAt (α - β) (v.rhs F t (α t) - v.rhs G t (β t)) t :=
        (hα.ode t ht).sub (hβ.ode t ht)
      have hD (t : ℝ) (ht : t ∈ Ioo (-2:ℝ) 2) :
          ‖v.rhs F t (α t) - v.rhs G t (β t)‖ ≤ K := by
        have ha := hf.lip _ _ _ _ (hα.range t ht) (hβ.range t ht)
        rw [sub_self, norm_zero] at ha
        have h₁ := hfg _ _ (hβ.range t ht)
        have h₂ := norm_sub_le_norm_sub_add_norm_sub (F (α t) (v.height t))
          (F (β t) (v.height t)) (G (β t) (v.height t))
        unfold Window.rhs
        rw [← mul_sub]
        unfold K
        exact (norm_mul_le _ _).trans
          (mul_le_mul v.widths (by linarith [ih t ht]) (norm_nonneg _) (by norm_num))
      intro t ht
      have hM := (convex_Ioo (-2:ℝ) 2).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun u hu => (hd u hu).hasDerivWithinAt) hD
        (show (0:ℝ) ∈ Ioo (-2:ℝ) 2 by constructor <;> norm_num) ht
      simp only [Pi.sub_apply, hα.initial, hβ.initial, sub_self, sub_zero, Real.norm_eq_abs] at hM
      have hle := hM.trans (mul_le_mul_of_nonneg_left (show |t| ≤ 2 from
        abs_le.mpr (Ioo_subset_Icc_self ht)) hK)
      unfold K at hle
      rw [pow_succ]
      linarith [show 0 ≤ ((1:ℝ)/2)^n by positivity]
  intro t ht
  have hc : Tendsto (fun _ : ℕ => η/64) atTop (𝓝 (η/64)) := tendsto_const_nhds
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  have hz : Tendsto (fun _ : ℕ => ‖α t - β t‖) atTop (𝓝 ‖α t - β t‖) :=
    tendsto_const_nhds
  simpa only [add_zero] using
    le_of_tendsto_of_tendsto' hz (hc.add hp) (fun n => hbound n t ht)

theorem slope_difference (hα : v.Solution F α) (hβ : v.Solution G β)
    (hf : Controlled F) (hη : 0 ≤ η)
    (hfg : ∀ x y, box x y → ‖F x y - G x y‖ ≤ η) (t : ℝ) (ht : t ∈ Ioo (-2:ℝ) 2) :
    ‖F (α t) (v.height t) - G (β t) (v.height t)‖ ≤ 2*η := by
  have ha := hf.lip _ _ _ _ (hα.range t ht) (hβ.range t ht)
  rw [sub_self, norm_zero] at ha
  have h₁ := hfg _ _ (hβ.range t ht)
  have h₂ := norm_sub_le_norm_sub_add_norm_sub (F (α t) (v.height t))
    (F (β t) (v.height t)) (G (β t) (v.height t))
  linarith [hα.difference hβ hf hη hfg t ht]

end Window.Solution

/-- Estimates in the physical coordinate on one beam. -/
def OnBeam (P Q : ℝ → ℝ) (a r η : ℝ) : Prop :=
  ∀ t ∈ Ioo (-2:ℝ) 2,
    |P (a+r*t) - Q (a+r*t)| ≤ 4*r*η ∧
    |deriv P (a+r*t) - deriv Q (a+r*t)| ≤ 2*η

theorem onBeam_of_derivatives {p q : ℝ → ℝ} {r : ℝ} (a : ℝ)
    (hr : 0 < r) (hη : 0 ≤ η) (h0 : p 0 = q 0)
    (hD : ∀ t ∈ Ioo (-2:ℝ) 2, ∃ u w : ℝ, HasDerivAt p (r*u) t ∧
      HasDerivAt q (r*w) t ∧ |u-w| ≤ 2*η) :
    OnBeam (physical p a r) (physical q a r) a r η := by
  have hd (t : ℝ) (ht : t ∈ Ioo (-2:ℝ) 2) :
      DifferentiableAt ℝ (p-q) t := by
    obtain ⟨_,_,hp,hq,_⟩ := hD t ht
    exact (hp.sub hq).differentiableAt
  have hh (t : ℝ) (ht : t ∈ Ioo (-2:ℝ) 2) :
      ‖deriv (p-q) t‖ ≤ r*(2*η) := by
    obtain ⟨u,w,hp,hq,he⟩ := hD t ht
    rw [(hp.sub hq).deriv, ← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left he hr.le
  intro t ht
  have hM := (convex_Ioo (-2:ℝ) 2).norm_image_sub_le_of_norm_deriv_le hd hh
    (show (0:ℝ) ∈ Ioo (-2:ℝ) 2 by constructor <;> norm_num) ht
  simp only [Pi.sub_apply, h0, sub_self, sub_zero, Real.norm_eq_abs] at hM
  constructor
  · rw [physical_value _ _ _ hr.ne', physical_value _ _ _ hr.ne']
    have hle := mul_le_mul_of_nonneg_left
      (show |t| ≤ 2 from abs_le.mpr (Ioo_subset_Icc_self ht))
      (show 0 ≤ r*(2*η) by positivity)
    linarith
  · obtain ⟨u,w,hp,hq,he⟩ := hD t ht
    rw [(physical_derivative a hr.ne' hp).deriv, (physical_derivative a hr.ne' hq).deriv]
    exact he

def Window.leftGraphOf (v : Window) (α : ℝ → Pair) : ℝ → ℝ :=
  physical (fun t => (α t).1) v.a.1 v.b.1

def Window.rightGraphOf (v : Window) (α : ℝ → Pair) : ℝ → ℝ :=
  physical (fun t => (α t).2) v.a.2 v.b.2

theorem Window.Solution.compare (hα : v.Solution F α) (hβ : v.Solution G β)
    (hf : Controlled F) (hη : 0 ≤ η)
    (hfg : ∀ x y, box x y → ‖F x y - G x y‖ ≤ η)
    (hr : 0 < v.b.1) (hs : 0 < v.b.2) :
    OnBeam (v.leftGraphOf α) (v.leftGraphOf β) v.a.1 v.b.1 η ∧
    OnBeam (v.rightGraphOf α) (v.rightGraphOf β) v.a.2 v.b.2 η := by
  constructor
  · apply onBeam_of_derivatives v.a.1 hr hη (by simp [hα.initial, hβ.initial])
    intro t ht
    refine ⟨(F (α t) (v.height t)).1, (G (β t) (v.height t)).1, ?_, ?_, ?_⟩
    · exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hα.ode t ht)
    · exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hβ.ode t ht)
    · exact (pair_fst (F (α t) (v.height t) - G (β t) (v.height t))).trans
        (hα.slope_difference hβ hf hη hfg t ht)
  · apply onBeam_of_derivatives v.a.2 hs hη (by simp [hα.initial, hβ.initial])
    intro t ht
    refine ⟨(F (α t) (v.height t)).2, (G (β t) (v.height t)).2, ?_, ?_, ?_⟩
    · exact (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hα.ode t ht)
    · exact (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hβ.ode t ht)
    · exact (pair_snd (F (α t) (v.height t) - G (β t) (v.height t))).trans
        (hα.slope_difference hβ hf hη hfg t ht)

end Billiards.Optics
