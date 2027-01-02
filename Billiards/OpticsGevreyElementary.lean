module

public import Billiards.OpticsGevreyJets

@[expose] public section

/-! # Elementary functions used by the regular level construction -/

noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace Billiards.Optics.Gevrey

variable {f : ℝ → ℝ} {S : Set ℝ}

theorem bounded_jets {D : ℝ} (hf : ContDiff ℝ ∞ f)
    (h : ∀ n, ∀ x ∈ S, ‖iteratedDeriv n f x‖ ≤ D) : Jets S f := by
  refine ⟨fun _ _ => hf.contDiffAt,fun s hs => ⟨max 1 D,le_max_left _ _,?_⟩⟩
  intro j x hx
  have hh : 1 ≤ max 1 D := le_max_left _ _
  exact ((h j x hx).trans (le_max_right 1 D)).trans
    ((le_self_pow₀ hh (by omega : j+1 ≠ 0)).trans
      (le_mul_of_one_le_right (by positivity) (factor_ge j (by linarith : 0 ≤ s))))

theorem sin_global : Global Real.sin := by
  intro S _
  exact bounded_jets (D := 1) Real.contDiff_sin
    (fun n x _ => by rw [Real.norm_eq_abs]; exact Real.abs_iteratedDeriv_sin_le_one n x)

theorem cos_global : Global Real.cos := by
  intro S _
  exact bounded_jets (D := 1) Real.contDiff_cos
    (fun n x _ => by rw [Real.norm_eq_abs]; exact Real.abs_iteratedDeriv_cos_le_one n x)

theorem exp_global : Global Real.exp := by
  intro S hs
  obtain ⟨D,hD⟩ := hs.exists_bound_of_continuousOn Real.continuous_exp.continuousOn
  apply bounded_jets (D := D) Real.contDiff_exp
  intro n x hx
  rw [iteratedDeriv_eq_iterate,Real.iter_deriv_exp]
  exact hD x hx

theorem const_jets (S : Set ℝ) (c : ℝ) : Jets S (fun _ => c) := by
  apply bounded_jets (D := ‖c‖) contDiff_const
  intro n x _
  cases n with
  | zero => simp
  | succ n => simp [iteratedDeriv_succ']

theorem id_global : Global (fun x => x) := by
  intro S hs
  obtain ⟨D,hD⟩ := hs.exists_bound_of_continuousOn continuous_id.continuousOn
  apply bounded_jets (D := max D 1) contDiff_id
  intro n x hx
  cases n with
  | zero =>
    rw [iteratedDeriv_zero]
    exact (hD x hx).trans (le_max_left _ _)
  | succ n =>
    have hh : deriv (id : ℝ → ℝ) = fun _ => (1:ℝ) := funext fun x => (hasDerivAt_id' x).deriv
    rw [iteratedDeriv_succ',hh]
    rw [iteratedDeriv_const]
    split
    · rw [norm_one]; exact le_max_right _ _
    · rw [norm_zero]; exact zero_le_one.trans (le_max_right _ _)

theorem Jets.div_const (h : Jets S f) (c : ℝ) : Jets S (fun x => f x/c) := by
  simpa only [div_eq_mul_inv] using h.mul (const_jets _ c⁻¹)

end Billiards.Optics.Gevrey
