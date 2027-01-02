module

public import Billiards.OpticsGevreyStrip

@[expose] public section

/-!
# Uniform univariate Gevrey bounds on sets
-/

noncomputable section
open Set
open scoped ContDiff

namespace Billiards.Optics.Gevrey

structure Jets (S : Set ℝ) (f : ℝ → ℝ) : Prop where
  smooth : ∀ x ∈ S, ContDiffAt ℝ ∞ f x
  order : ∀ s : ℝ, 1 < s → ∃ C : ℝ, 1 ≤ C ∧
    ∀ j, ∀ x ∈ S, ‖iteratedDeriv j f x‖ ≤ weight C s j

def Global (f : ℝ → ℝ) : Prop := ∀ S, IsCompact S → Jets S f

variable {f g : ℝ → ℝ} {S T : Set ℝ}

theorem AllOrders.jets (h : AllOrders f) (S : Set ℝ) : Jets S f := by
  refine ⟨fun _ _ => h.smooth.contDiffAt,?_⟩
  intro s hs
  obtain ⟨C,hC,hb⟩ := h.order s hs
  exact ⟨C,hC,fun j x _ => hb j x⟩

theorem OnStrip.jets {δ : ℝ} (h : OnStrip δ f) : Jets {x | |x| ≤ 2*δ} f :=
  ⟨h.smooth,h.order⟩

theorem Jets.mono (h : Jets S f) (ht : T ⊆ S) : Jets T f := by
  refine ⟨fun x hx => h.smooth x (ht hx),?_⟩
  intro s hs
  obtain ⟨C,hC,hb⟩ := h.order s hs
  exact ⟨C,hC,fun j x hx => hb j x (ht hx)⟩

theorem Jets.continuousOn (h : Jets S f) : ContinuousOn f S :=
  fun x hx => (h.smooth x hx).continuousAt.continuousWithinAt

theorem Jets.add (h : Jets S f) (k : Jets S g) : Jets S (fun x => f x + g x) := by
  refine ⟨fun x hx => (h.smooth x hx).add (k.smooth x hx),?_⟩
  intro s hs
  obtain ⟨C,hC,h₁⟩ := h.order s hs
  obtain ⟨D,hD,h₂⟩ := k.order s hs
  refine ⟨2*max C D,by linarith [le_max_left C D],?_⟩
  intro j x hx
  change ‖iteratedDeriv j (f+g) x‖ ≤ _
  rw [iteratedDeriv_add ((h.smooth x hx).of_le (by simp)) ((k.smooth x hx).of_le (by simp))]
  exact (norm_add_le _ _).trans ((add_le_add (h₁ j x hx) (h₂ j x hx)).trans (add_cost hC hD j))

theorem Jets.sub (h : Jets S f) (k : Jets S g) : Jets S (fun x => f x - g x) := by
  refine ⟨fun x hx => (h.smooth x hx).sub (k.smooth x hx),?_⟩
  intro s hs
  obtain ⟨C,hC,h₁⟩ := h.order s hs
  obtain ⟨D,hD,h₂⟩ := k.order s hs
  refine ⟨2*max C D,by linarith [le_max_left C D],?_⟩
  intro j x hx
  change ‖iteratedDeriv j (f-g) x‖ ≤ _
  rw [iteratedDeriv_sub ((h.smooth x hx).of_le (by simp)) ((k.smooth x hx).of_le (by simp))]
  exact (norm_sub_le _ _).trans ((add_le_add (h₁ j x hx) (h₂ j x hx)).trans (add_cost hC hD j))

theorem Jets.neg (h : Jets S f) : Jets S (fun x => -f x) := by
  refine ⟨fun x hx => (h.smooth x hx).neg,?_⟩
  intro s hs
  obtain ⟨C,hC,h₁⟩ := h.order s hs
  refine ⟨C,hC,?_⟩
  intro j x hx
  change ‖iteratedDeriv j (-f) x‖ ≤ _
  rw [iteratedDeriv_neg,norm_neg]
  exact h₁ j x hx

theorem Jets.mul (h : Jets S f) (k : Jets S g) : Jets S (fun x => f x * g x) := by
  refine ⟨fun x hx => (h.smooth x hx).mul (k.smooth x hx),?_⟩
  intro s hs
  obtain ⟨C,hC,h₁⟩ := h.order s hs
  obtain ⟨D,hD,h₂⟩ := k.order s hs
  refine ⟨2*(C*D),by linarith [one_le_mul_of_one_le_of_one_le hC hD],?_⟩
  intro j x hx
  change ‖iteratedDeriv j (f*g) x‖ ≤ _
  simpa only [one_pow,one_mul,mul_one] using scaled_mul hC hD (by linarith : 0 ≤ s)
    (h.smooth x hx) (k.smooth x hx) zero_le_one zero_le_one zero_le_one
    (fun n => by simpa using h₁ n x hx) (fun n => by simpa using h₂ n x hx) j

theorem increase {C s : ℝ} (hC : 1 ≤ C) (hs : 1 < s) (j : ℕ) :
    weight C s (j+1) ≤ weight (C^2 * (2:ℝ)^s) s j := by
  have hu : (j:ℝ)+1 ≤ (2:ℝ)^(j+1) := by
    exact_mod_cast (Nat.lt_two_pow_self (n := j+1)).le
  have hc : C^(j+1+1) ≤ (C^2)^(j+1) := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hC (by omega)
  have hp := Real.rpow_le_rpow (by positivity) hu (by linarith : 0 ≤ s)
  rw [← Real.rpow_natCast_mul (by norm_num),mul_comm,Real.rpow_mul_natCast (by norm_num)] at hp
  unfold weight
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
    Real.mul_rpow (by positivity) (by positivity),← mul_assoc,mul_pow (C^2)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul hc hp (by positivity) (by positivity)) (by positivity)

theorem Jets.diff (h : Jets S f) : Jets S (deriv f) := by
  refine ⟨fun x hx => (h.smooth x hx).derivWithin le_rfl,?_⟩
  intro s hs
  obtain ⟨C,hC,h₁⟩ := h.order s hs
  have hd : 1 ≤ C^2 * (2:ℝ)^s := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC)
    (Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) (by linarith : 0 ≤ s))
  refine ⟨_,hd,?_⟩
  intro j x hx
  rw [← iteratedDeriv_succ']
  exact (h₁ (j+1) x hx).trans (increase hC hs j)

end Billiards.Optics.Gevrey
