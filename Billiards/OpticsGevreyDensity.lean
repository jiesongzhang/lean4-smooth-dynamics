module

public import Billiards.OpticsGevreyFlat
public import Billiards.Rounding

@[expose] public section

/-!
# A compactly supported density of every order s > 1

The same density works for all orders. Its normalized integral will
supply the two transitions of a cutoff.
-/

noncomputable section

open Filter Topology
open scoped ContDiff ENat

namespace Billiards.Optics.Gevrey

def density (x : ℝ) := germ x * germ (1-x)

theorem density_smooth : ContDiff ℝ ∞ density :=
  germ_smooth.mul (germ_smooth.comp (contDiff_const.sub contDiff_id))

theorem density_nonneg (x : ℝ) : 0 ≤ density x := by
  have h (y : ℝ) : 0 ≤ germ y := by unfold germ; split <;> positivity
  exact mul_nonneg (h _) (h _)

theorem density_pos {x : ℝ} (hx : 0 < x) (hu : x < 1) : 0 < density x := by
  rw [density,germ,germ,ite_eq_left hx,ite_eq_left (sub_pos.mpr hu)]
  positivity

theorem density_zero {x : ℝ} (h : x ≤ 0 ∨ 1 ≤ x) : density x = 0 := by
  rcases h with h|h
  · rw [density,germ,ite_eq_right (not_lt.mpr h),zero_mul]
  · have hg : germ (1-x) = 0 := by rw [germ,ite_eq_right (not_lt.mpr (sub_nonpos.mpr h))]
    rw [density,hg,mul_zero]

theorem density_outside {x : ℝ} (h : x < 0 ∨ 1 < x) (j : ℕ) :
    iteratedDeriv j density x = 0 := by
  have he : density =ᶠ[𝓝 x] (0 : ℝ → ℝ) := by
    rcases h with h|h
    · filter_upwards [gt_mem_nhds h] with y hy
      exact density_zero (.inl (le_of_lt hy))
    · filter_upwards [lt_mem_nhds h] with y hy
      exact density_zero (.inr (le_of_lt hy))
  simp only [he.iteratedDeriv_eq j,iteratedDeriv_const_zero,Pi.zero_apply]

theorem density_all : AllOrders density := by
  refine ⟨density_smooth,?_⟩
  intro s hs
  obtain ⟨p,hp,hm⟩ := inverse_small (sub_pos.mpr hs)
  let C := max 1 (8*factor p)
  have hc : 1 ≤ C := le_max_left _ _
  have hc' : 0 < C := zero_lt_one.trans_le hc
  have hd : 1 ≤ 2*(C*C) := by nlinarith
  refine ⟨2*(C*C),hd,?_⟩
  intro j x
  by_cases hx : 0 ≤ x ∧ x ≤ 1
  · have hl (u : ℝ) (hu : u ≤ 1) (i : ℕ) :
        ‖iteratedDeriv i germ u‖ ≤ weight C s i :=
      (germ_weight hp hu i).trans (weight_mono hc'.le le_rfl (by linarith) i)
    have hr (i : ℕ) :
        ‖iteratedDeriv i (fun y => germ (1-y)) x‖ ≤ weight C s i := by
      rw [iteratedDeriv_comp_const_sub (f := germ) (s := (1:ℝ))]
      simpa using hl (1-x) (by linarith [hx.1]) i
    have hh : ContDiff ℝ ∞ (fun y => germ (1-y)) :=
      germ_smooth.comp (contDiff_const.sub contDiff_id)
    have he := scaled_mul hc hc (by linarith : 0 ≤ s) (germ_smooth.contDiffAt (x := x))
      hh.contDiffAt (a := 1) (b := 1) (r := 1) zero_le_one zero_le_one zero_le_one
      (fun i => by simpa using hl x hx.2 i) (fun i => by simpa using hr i) j
    change ‖iteratedDeriv j (germ * (fun y => germ (1-y))) x‖ ≤ _
    simpa using he
  · have ho : x < 0 ∨ 1 < x := by
      by_contra! hn
      exact hx hn
    rw [density_outside ho,norm_zero]
    exact weight_nonneg (by positivity) _ _

def mass := Rounding.primitive density 1

theorem mass_pos : 0 < mass := by
  obtain ⟨u,hu,h⟩ := Rounding.variation (Rounding.primitive_deriv density_smooth.continuous)
    (zero_lt_one : (0:ℝ) < 1)
  rw [Rounding.primitive_zero,sub_zero,sub_zero,mul_one] at h
  rw [mass,h]
  exact density_pos hu.1 hu.2

end Billiards.Optics.Gevrey
