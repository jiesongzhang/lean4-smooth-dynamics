module

public import Billiards.Oracle
public import Billiards.Paired

/-!
# Uniform evaluation of the infinite smooth sum

Two numerical inputs are isolated: an effective binary upper bound for
the constants in the Leibniz estimate and a uniform value algorithm for
the finite truncations. There is no derivative oracle for these finite
sums. The derivative computation uses the global, rather than the local,
scale estimates.
-/

@[expose] public section
noncomputable section
namespace Billiards.Gluing
open Effective Coding

variable {ι : Type*} {B : ι → Beam} {f : ι → ℝ → ℝ}
    {lo hi : ℝ} {M : ℕ} {C : ℕ → ℝ} {l : ι → ℕ}

def EffectiveBounds (C : ℕ → ℝ) (lo hi : ℝ) : Prop :=
  ∃ b : ℕ → ℕ, Computable b ∧ ∀ k, C k * (hi-lo) ≤ 2^(b k)

def FiniteSamples (f : ι → ℝ → ℝ) (s : ℕ → Finset ι) : Prop :=
  ∃ P : Queries → Number, Computable P ∧
    ∀ N x n, ‖real (P (N,x,n)) - (∑ i ∈ s N, f i) (real x)‖ ≤ step n

namespace Side
variable (S : Side B f lo hi M C l)
include S

theorem majorized (hc : EffectiveBounds C lo hi) : Majorized (correction f) := by
  obtain ⟨b,hb,he⟩ := hc
  let a (k : ℕ) := b (k+1) + (k+1)*(k+1)
  have ha : Computable a := Primrec.nat_add.to_comp.comp (hb.comp Computable.succ)
    (Primrec.nat_mul.to_comp.comp Computable.succ Computable.succ)
  refine ⟨a,ha,?_⟩
  intro k t
  refine (S.sum_bound (k+1) t).trans ?_
  have h₁ := S.nonneg (k+1)
  have h₂ := sub_nonneg.mpr S.bounds
  have hh : (1:ℝ) ≤ 2^(2*M) := one_le_pow₀ (by norm_num)
  calc
    major C M (k+1) * (hi-lo) ≤ C (k+1) * (2:ℝ)^((k+1)^2) * (hi-lo) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (div_le_self (by positivity) hh) h₁) h₂
    _ = C (k+1) * (hi-lo) * 2^((k+1)^2) := by ring
    _ ≤ _ := by
      rw [show a k = b (k+1) + (k+1)^2 by simp [a,pow_two],pow_add]
      exact mul_le_mul_of_nonneg_right (he _) (by positivity)

theorem sampled (s : ℕ → Finset ι) (cover : ∀ n i, l i ≤ n → i ∈ s n)
    (hs : FiniteSamples f s) (hc : EffectiveBounds C lo hi) :
    Sampled (correction f) := by
  obtain ⟨P,hP,he⟩ := hs
  obtain ⟨b,_,hb⟩ := hc
  let g (z : Number × ℕ) : Queries := (b 0 + (z.2+1),z.1,z.2+1)
  have hg : Computable g :=
    (Primrec.nat_add.to_comp.comp (Computable.const (b 0))
      (Computable.succ.comp Computable.snd)).pair
        (Computable.fst.pair (Computable.succ.comp Computable.snd))
  refine ⟨P ∘ g,hP.comp hg,?_⟩
  intro x n
  let N := b 0 + (n+1)
  have ht := S.modulus 0 (n+1) (b 0) (hb 0) (s N)
    (fun i hi' ↦ cover N i (by simpa [N] using hi')) (real x)
  rw [iteratedDeriv_zero,Pi.sub_apply,norm_sub_rev] at ht
  have h' : ‖(∑ i ∈ s N, f i) (real x) - correction f (real x)‖ ≤ step (n+1) := by
    simpa only [step,one_div] using ht
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (he N x (n+1)) h').trans_eq (half_step n))

theorem smooth_name (s : ℕ → Finset ι) (cover : ∀ n i, l i ≤ n → i ∈ s n)
    (hs : FiniteSamples f s) (hc : EffectiveBounds C lo hi) :
    SmoothName (correction f) :=
  from_samples S.smooth_sum (S.sampled s cover hs hc) (S.majorized hc)

end Side
end Billiards.Gluing
