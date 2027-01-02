module

public import Billiards.OpticsGevreyBinomial

@[expose] public section

/-!
# A quantitative composition estimate

Use a common large parameter B to estimate derivatives through a finite
order. Composition increases the leading constant but does not increase
B once B is sufficiently large. This form also applies to derivatives
defined recursively by an ordinary differential equation.
-/

noncomputable section
open Finset Filter Topology
open scoped ContDiff

namespace Billiards.Optics.Gevrey

variable {x A B C s : ℝ} {f g : ℝ → ℝ}

theorem smooth_jet (h : ContDiffAt ℝ ∞ f x) (k : ℕ) :
    ContDiffAt ℝ ∞ (iteratedDeriv k f) x := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact ih.derivWithin le_rfl

theorem chain_sum (hf : ContDiffAt ℝ ∞ f (g x)) (hg : ContDiffAt ℝ ∞ g x) (k n : ℕ) :
    iteratedDeriv (n+1) (iteratedDeriv k f ∘ g) x =
      ∑ i ∈ range (n+1), (n.choose i:ℝ) *
        iteratedDeriv i (iteratedDeriv (k+1) f ∘ g) x * iteratedDeriv (n-i+1) g x := by
  have h₁ : ContDiffAt ℝ 1 (iteratedDeriv k f) (g x) := (smooth_jet hf k).of_le (by simp)
  have h₂ : ContDiffAt ℝ 1 g x := hg.of_le (by simp)
  have he : deriv (iteratedDeriv k f ∘ g) =ᶠ[𝓝 x]
      (iteratedDeriv (k+1) f ∘ g) * deriv g := by
    filter_upwards [hg.continuousAt.eventually (h₁.eventually (by simp)),
      h₂.eventually (by simp)] with y hy hz
    rw [iteratedDeriv_succ]
    exact (hy.differentiableAt_one.hasDerivAt.comp y hz.differentiableAt_one.hasDerivAt).deriv
  have h₃ : ContDiffAt ℝ ∞ (deriv g) x := hg.derivWithin le_rfl
  rw [iteratedDeriv_succ',he.iteratedDeriv_eq n,
    iteratedDeriv_mul (((smooth_jet hf (k+1)).comp x hg).of_le (by simp)) (h₃.of_le (by simp))]
  simp_rw [iteratedDeriv_succ' (f := g)]

/-- The first through N-th derivatives with a shared scale. -/
def Control (A B s : ℝ) (N : ℕ) (g : ℝ → ℝ) (x : ℝ) : Prop :=
  ∀ n < N, ‖iteratedDeriv (n+1) g x‖ ≤ A * B^n * fac s n

theorem combine {n i : ℕ} (hi : i ≤ n) (k : ℕ)
    (hs : 1 < s) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) {v u : ℝ}
    (hv : ‖v‖ * budget s ≤ C^(k+1) * B^i * fac s (k+i))
    (hu : ‖u‖ ≤ A * B^(n-i) * fac s (n-i)) :
    ‖(n.choose i:ℝ)*v*u‖ * budget s ≤
      bin s n i * (A*C^(k+1)*B^n*fac s (k+n)) := by
  have hh := fac_pos s (k+i)
  rw [norm_mul,norm_mul,Real.norm_natCast]
  calc
    _ = (n.choose i:ℝ) * (‖v‖ * budget s) * ‖u‖ := by ring
    _ ≤ (n.choose i:ℝ) * (C^(k+1) * B^i * fac s (k+i)) * (A * B^(n-i) * fac s (n-i)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hv (by positivity)) hu (norm_nonneg _) (by positivity)
    _ = ((n.choose i:ℝ)*fac s (k+i)*fac s (n-i))*(A*C^(k+1)*(B^i*B^(n-i))) := by ring
    _ ≤ _ := by
      rw [← pow_add,Nat.add_sub_of_le hi]
      exact (mul_le_mul_of_nonneg_right (shifted_fac hs k hi)
        (by positivity : 0 ≤ A*C^(k+1)*B^n)).trans_eq (by ring)

theorem composition (hf : ContDiffAt ℝ ∞ f (g x)) (hg : ContDiffAt ℝ ∞ g x)
    (hs : 1 < s) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hb : A*C*budget s ≤ B)
    (h : ∀ k, ‖iteratedDeriv (k+1) f (g x)‖ * budget s ≤ C^(k+1) * fac s k)
    {N : ℕ} (hg' : Control A B s N g x) : Control (A*C) B s N (f ∘ g) x := by
  have hbudget := budget_pos hs
  have aux (n : ℕ) (hn : n < N) (k : ℕ) :
      ‖iteratedDeriv (n+1) (iteratedDeriv k f ∘ g) x‖ ≤ A*C^(k+1)*B^n*fac s (k+n) := by
    revert hn k
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn k
      have h₁ (i : ℕ) (hi : i ≤ n) :
          ‖iteratedDeriv i (iteratedDeriv (k+1) f ∘ g) x‖ * budget s ≤
            C^(k+1)*B^i*fac s (k+i) := by
        cases i with
        | zero => simpa using h k
        | succ i =>
          have he := mul_le_mul_of_nonneg_right (ih i (by omega) (by omega) (k+1)) hbudget.le
          have hp := fac_pos s (k+i.succ)
          rw [show k+1+i = k+i.succ by omega] at he
          refine he.trans ?_
          refine le_trans ?_ ((mul_le_mul_of_nonneg_left hb
            (by positivity : 0 ≤ C^(k+1)*B^i*fac s (k+i.succ))).trans_eq ?_)
          · exact le_of_eq (by ring)
          · rw [pow_succ B]
            ring
      rw [chain_sum hf hg]
      apply le_of_mul_le_mul_right _ hbudget
      refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) hbudget.le).trans ?_
      rw [Finset.sum_mul]
      have hw := fac_pos s (k+n)
      have h₂ := mul_le_mul_of_nonneg_right (bin_sum hs n)
        (by positivity : 0 ≤ A*C^(k+1)*B^n*fac s (k+n))
      rw [Finset.sum_mul,mul_comm (budget s)] at h₂
      refine le_trans (Finset.sum_le_sum ?_) h₂
      intro i hi
      have hi' := Nat.lt_succ_iff.mp (mem_range.mp hi)
      exact combine hi' k hs hA hB hC (h₁ i hi') (hg' (n-i) (by omega))
  intro n hn
  simpa using aux n hn 0

end Billiards.Optics.Gevrey
