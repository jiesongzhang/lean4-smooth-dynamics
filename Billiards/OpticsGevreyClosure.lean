module

public import Billiards.OpticsGevreyJets
public import Billiards.OpticsGevreyComposition

@[expose] public section

/-!
# Closure under composition and integration
-/

noncomputable section
open Set
open scoped ContDiff

namespace Billiards.Optics.Gevrey

variable {f g : ℝ → ℝ} {S T : Set ℝ} {s : ℝ}

/-- Bounds with one spare factor for the binomial convolution. -/
theorem Jets.reserved (h : Jets S f) (hs : 1 < s) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ k, ∀ x ∈ S,
      ‖iteratedDeriv (k+1) f x‖ * budget s ≤ C^(k+1) * fac s k := by
  obtain ⟨D,hD,hd⟩ := h.diff.order s hs
  let M := max 1 (budget s)
  have hm : 1 ≤ M := le_max_left _ _
  have hp := budget_pos hs
  refine ⟨D*M,one_le_mul_of_one_le_of_one_le hD hm,?_⟩
  intro k x hx
  rw [iteratedDeriv_succ',mul_pow]
  have hv : budget s ≤ M^(k+1) :=
    (le_max_right _ _).trans (le_self_pow₀ hm (by omega))
  refine (mul_le_mul (hd k x hx) hv hp.le (weight_nonneg (zero_le_one.trans hD) _ _)).trans_eq ?_
  unfold weight fac
  ring

theorem Jets.control (h : Jets S f) (hs : 1 < s) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ B ≥ D, ∀ x ∈ S, ∀ N, Control D B s N f x := by
  obtain ⟨D,hD,hd⟩ := h.diff.order s hs
  refine ⟨D,hD,?_⟩
  intro B hB x hx N n _
  rw [iteratedDeriv_succ']
  refine (hd n x hx).trans ?_
  unfold weight fac
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hD) hB n)
      (zero_le_one.trans hD)) (by positivity)

theorem Jets.of_control (hs : IsCompact S) (hf : ∀ x ∈ S, ContDiffAt ℝ ∞ f x)
    (hb : ∀ s : ℝ, 1 < s → ∃ A B : ℝ, 1 ≤ A ∧ 1 ≤ B ∧
      ∀ x ∈ S, ∀ N, Control A B s N f x) : Jets S f := by
  obtain ⟨R,hR⟩ := hs.exists_bound_of_continuousOn (show ContinuousOn f S from
    fun x hx => (hf x hx).continuousAt.continuousWithinAt)
  refine ⟨hf,?_⟩
  intro s ht
  obtain ⟨A,B,hA,hB,h⟩ := hb s ht
  let C := max R (max A B)
  have ha : A ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hb' : B ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hC := hA.trans ha
  refine ⟨C,hC,?_⟩
  intro j x hx
  cases j with
  | zero =>
    simpa [weight] using (hR x hx).trans (show R ≤ C from le_max_left _ _)
  | succ n =>
    refine (h x hx (n+1) n (by omega)).trans ?_
    have hx' : A*B^n ≤ C^(n+1+1) := by
      refine le_trans ?_ (pow_le_pow_right₀ hC (by omega : n+1 ≤ n+1+1))
      rw [pow_succ']
      exact mul_le_mul ha (pow_le_pow_left₀ (by positivity) hb' _) (by positivity) (by positivity)
    have hh : (n.factorial:ℝ) ≤ ((n+1).factorial:ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega : n ≤ n+1)
    exact mul_le_mul hx' (Real.rpow_le_rpow (by positivity) hh (by linarith : 0 ≤ s))
      (fac_pos _ _).le (by positivity)

theorem Jets.comp (h : Jets T f) (k : Jets S g) (hs : IsCompact S) (hg : MapsTo g S T) :
    Jets S (fun x => f (g x)) := by
  apply Jets.of_control hs (fun x hx => (h.smooth _ (hg hx)).comp _ (k.smooth x hx))
  intro s ht
  obtain ⟨D,hD,hd⟩ := k.control ht
  obtain ⟨C,hC,hc⟩ := h.reserved ht
  let B := max D (D*C*budget s)
  have hb : D ≤ B := le_max_left _ _
  have hB := hD.trans hb
  refine ⟨D*C,B,one_le_mul_of_one_le_of_one_le hD hC,hB,?_⟩
  intro x hx N
  exact composition (h.smooth _ (hg hx)) (k.smooth x hx) ht (by positivity) (by positivity)
    (by positivity) (le_max_right _ _) (fun j => hc j _ (hg hx)) (hd B hb x hx N)

theorem Global.comp (h : Global f) (k : Jets S g) (hs : IsCompact S) :
    Jets S (fun x => f (g x)) :=
  (h _ (hs.image_of_continuousOn k.continuousOn)).comp k hs (mapsTo_image g S)

theorem Jets.of_deriv (hs : IsCompact S) (hf : ContDiff ℝ ∞ f)
    (h : Jets S (deriv f)) : Jets S f := by
  apply Jets.of_control hs (fun _ _ => hf.contDiffAt)
  intro s ht
  obtain ⟨C,hC,hb⟩ := h.order s ht
  refine ⟨C,C,hC,hC,?_⟩
  intro x hx N n _
  rw [iteratedDeriv_succ']
  simpa only [weight,fac,pow_succ'] using hb n x hx

end Billiards.Optics.Gevrey
