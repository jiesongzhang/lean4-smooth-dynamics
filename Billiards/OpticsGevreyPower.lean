module

public import Billiards.OpticsGevreyJets
public import Billiards.OpticsGevreyComposition

@[expose] public section

/-! # Fractional powers on compact subsets of the positive axis -/

noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace Billiards.Optics.Gevrey

def power (a : ℝ) (x : ℝ) := x^a

theorem power_recurrence (a : ℝ) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    x * iteratedDeriv (n+1) (power a) x = (a-n)*iteratedDeriv n (power a) x := by
  induction n generalizing x with
  | zero =>
    rw [iteratedDeriv_one,iteratedDeriv_zero,Nat.cast_zero,sub_zero]
    unfold power
    rw [(Real.hasDerivAt_rpow_const (Or.inl hx.ne')).deriv,Real.rpow_sub hx,Real.rpow_one]
    field_simp
  | succ n ih =>
    have hh : ContDiffAt ℝ ∞ (power a) x := Real.contDiffAt_rpow_const_of_ne hx.ne'
    have hd (k : ℕ) : HasDerivAt (iteratedDeriv k (power a))
        (iteratedDeriv (k+1) (power a) x) x := by
      rw [iteratedDeriv_succ]
      exact ((smooth_jet hh k).differentiableAt (by simp)).hasDerivAt
    have he : (fun y => y * iteratedDeriv (n+1) (power a) y) =ᶠ[𝓝 x]
        (fun y => (a-n)*iteratedDeriv n (power a) y) := by
      filter_upwards [lt_mem_nhds hx] with y hy
      exact ih hy
    have hl := ((hasDerivAt_id' x).mul (hd (n+1))).deriv
    have hr := ((hd n).const_mul (a-n)).deriv
    have hm := hl.symm.trans (he.deriv_eq.trans hr)
    rw [Nat.cast_succ]
    linarith

theorem power_jets {S : Set ℝ} (hs : IsCompact S) (ht : ∀ x ∈ S, 0 < x)
    {a : ℝ} (ha : |a| ≤ 1) : Jets S (power a) := by
  have hf (x : ℝ) (hx : x ∈ S) : ContDiffAt ℝ ∞ (power a) x :=
    Real.contDiffAt_rpow_const_of_ne (ht x hx).ne'
  obtain ⟨D,hD⟩ := hs.exists_bound_of_continuousOn
    (show ContinuousOn (power a) S from fun x hx => (hf x hx).continuousAt.continuousWithinAt)
  obtain ⟨M,hM⟩ := hs.exists_bound_of_continuousOn
    (show ContinuousOn (fun x => x⁻¹) S from
      continuousOn_id.inv₀ fun x hx => (ht x hx).ne')
  let C := max 1 (max D M)
  have hC : 1 ≤ C := le_max_left _ _
  have hd : D ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hm : M ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨hf,?_⟩
  intro s hs'
  refine ⟨C,hC,?_⟩
  intro n x hx
  refine le_trans ?_ (weight_mono (zero_le_one.trans hC) le_rfl hs'.le n)
  unfold weight
  rw [Real.rpow_one]
  induction n with
  | zero => simpa using (hD x hx).trans hd
  | succ n ih =>
    have he := power_recurrence a n (ht x hx)
    have hp : ‖a-(n:ℝ)‖ ≤ n+1 := by
      refine (norm_sub_le _ _).trans ?_
      rw [Real.norm_natCast,Real.norm_eq_abs]
      linarith
    rw [← inv_mul_cancel_left₀ (ht x hx).ne' (iteratedDeriv (n+1+1) (power a) x),
      he,norm_mul,norm_mul,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    exact (mul_le_mul ((hM x hx).trans hm)
      (mul_le_mul hp ih (norm_nonneg _) (by positivity)) (by positivity)
      (zero_le_one.trans hC)).trans_eq (by ring)

end Billiards.Optics.Gevrey
