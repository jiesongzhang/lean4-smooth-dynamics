module

public import Billiards.EffectiveGluing
public import Billiards.OpticsGevreyWeight

/-!
# A single binary bound for every order

In an order-two Gevrey estimate one integer suffices to specify the
program for the derivative growth bound. No sequence of real constants
or moduli has to be selected recursively.
-/

@[expose] public section
namespace Billiards.Optics.Gevrey
open Billiards.Effective

def exponent (u j : ℕ) := u*(j+1)+(j*j)*2

theorem exponent_comp (u : ℕ) : Computable (exponent u) := by
  have m := Primrec.nat_mul.to_comp
  exact Primrec.nat_add.to_comp.comp (m.comp (Computable.const u) Computable.succ)
    (m.comp (m.comp Computable.id Computable.id) (Computable.const 2))

theorem factorial_binary (j : ℕ) : j.factorial ≤ 2^(j*j) := by
  induction j with
  | zero => simp
  | succ i ih =>
    rw [Nat.factorial_succ]
    refine (Nat.mul_le_mul (show i+1 ≤ 2^(i+1) from (Nat.lt_two_pow_self).le) ih).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by nlinarith)

theorem weight_binary {C : ℝ} (hc : 0 ≤ C) {u : ℕ} (hu : C ≤ 2^u) (j : ℕ) :
    weight C 2 j ≤ 2^(exponent u j) := by
  have hf : (j.factorial : ℝ) ≤ 2^(j*j) := by exact_mod_cast factorial_binary j
  rw [weight,Real.rpow_two,exponent,pow_add (2:ℝ),pow_mul (2:ℝ) u,pow_mul (2:ℝ) (j*j)]
  exact mul_le_mul (pow_le_pow_left₀ hc hu _) (pow_le_pow_left₀ (by positivity) hf _)
    (by positivity) (by positivity)

theorem weight_effective {C lo hi : ℝ} (hc : 0 ≤ C) (h : hi-lo ≤ 1) :
    Gluing.EffectiveBounds (weight C 2) lo hi := by
  obtain ⟨u,hu⟩ := pow_unbounded_of_one_lt C (show (1:ℝ) < 2 by norm_num)
  refine ⟨_,exponent_comp u,fun j ↦ ?_⟩
  exact (mul_le_of_le_one_right (weight_nonneg hc 2 j) h).trans (weight_binary hc hu.le j)

theorem AllOrders.effective {g : ℝ → ℝ} (h : AllOrders g) (hs : Sampled g) :
    SmoothName g := by
  obtain ⟨C,hC,hg⟩ := h.order 2 (by norm_num)
  obtain ⟨u,hu⟩ := pow_unbounded_of_one_lt C (show (1:ℝ) < 2 by norm_num)
  refine from_samples h.smooth hs ⟨_,(exponent_comp u).comp Computable.succ,?_⟩
  intro k t
  exact (hg _ _).trans (weight_binary (zero_le_one.trans hC) hu.le _)

end Billiards.Optics.Gevrey
