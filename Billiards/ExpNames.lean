module

public import Billiards.Arithmetic
public import Billiards.Brackets
public import Billiards.OpticsGevreyDensity
public import Billiards.Oracle
public import Billiards.Rounding

@[expose] public section

/-! # Inverting a strictly positive real family by certified search -/

namespace Billiards.Effective

variable {X : Type} [Primcodable X] {f : X → ℝ}

theorem Names.inverse (h : Names f) (hp : ∀ x, 0 < f x) :
    Names (fun x ↦ (f x)⁻¹) := by
  have hn : Names (fun z : X × Number ↦ real z.2) := Names.dyadic Computable.snd
  have hg : Names (fun z : X × Number ↦ real z.2 * f z.1) :=
    hn.multiply (h.reindex Computable.fst)
  refine crossing (fun x ↦ inv_pos.mpr (hp x)) (fun x t ↦ t * f x) ?_ ?_ hg
  · intro x t _
    rw [← one_div,lt_div_iff₀ (hp x)]
  · intro x t _
    rw [← one_div,div_lt_iff₀ (hp x)]

theorem Names.quotient (h : Names f) {g : X → ℝ} (hg : Names g) (hp : ∀ x, 0 < g x) :
    Names (fun x ↦ f x / g x) := by
  simpa only [div_eq_mul_inv] using h.multiply (hg.inverse hp)

end Billiards.Effective

/-!
# Exponentials and reciprocals in the smooth cutoff

A directed perturbation of the input avoids a decision about the sign
of an unknown real. General exponentials are quotients of two negative
exponentials, using the same computable translation for both.
-/

namespace Billiards.Effective
open Rounding

theorem exp_loss {x y : ℝ} (h : x ≤ y) (hy : y ≤ 0) :
    ‖Real.exp x - Real.exp y‖ ≤ y-x := by
  rcases h.eq_or_lt with rfl|hlt
  · simp
  obtain ⟨u,hu,he⟩ := variation Real.hasDerivAt_exp hlt
  rw [Real.norm_eq_abs,abs_sub_comm,abs_of_nonneg
    (sub_nonneg.mpr (Real.exp_le_exp.mpr hlt.le)),he]
  exact mul_le_of_le_one_left (sub_nonneg.mpr hlt.le)
    (Real.exp_le_one_iff.mpr (hu.2.le.trans hy))

variable {X : Type} [Primcodable X] {f : X → ℝ}

theorem Names.decay (h : Names f) (hf : ∀ x, f x ≤ 0) :
    Names (fun x ↦ Real.exp (f x)) := by
  obtain ⟨P,hp,he⟩ := h
  let m (z : X × ℕ) := z.2+1+1
  let d (z : X × ℕ) := Effective.add (P (z.1,m z)) (0,1,m z)
  have hs : Computable (fun z : X × ℕ ↦ z.2+1) := Computable.succ.comp Computable.snd
  have hm : Computable m := Computable.succ.comp hs
  have hd : Computable d := add_comp (hp.comp (Computable.fst.pair hm))
    ((Computable.const 0).pair ((Computable.const 1).pair hm))
  refine ⟨fun z ↦ Effective.decay (d z) (z.2+1),decay_comp hd hs,?_⟩
  intro x n
  have ha := he x (n+1+1)
  rw [Real.norm_eq_abs,abs_le] at ha
  have hh : real (d (x,n)) = real (P (x,n+1+1)) - step (n+1+1) := by
    unfold d m
    dsimp only
    rw [real_add,show real (0,1,n+1+1) = -step (n+1+1) by simp [real,step],sub_eq_add_neg]
  have hu : real (d (x,n)) ≤ f x := by linarith [ha.2]
  have hl : f x - real (d (x,n)) ≤ step (n+1) := by linarith [ha.1,half_step (n+1)]
  have h₁ := decay_error _ (n+1) (hu.trans (hf x))
  have h₂ := (exp_loss hu (hf x)).trans hl
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add h₁ h₂).trans_eq (half_step n))

theorem Names.exponential (h : Names f) : Names (fun z ↦ Real.exp (f z)) := by
  let g (x : X) := f x * f x + 1
  have hg : Names g := (h.multiply h).add Names.one
  have h₁ := (h.sub hg).decay (fun x ↦ show f x-g x ≤ 0 by
    unfold g; nlinarith [sq_nonneg (f x-1/2)])
  have h₂ := hg.neg.decay (fun x ↦ show -g x ≤ 0 by
    unfold g; nlinarith [sq_nonneg (f x)])
  have hh := h₁.quotient h₂ (fun _ ↦ Real.exp_pos _)
  have he (x : X) : Real.exp (f x-g x) / Real.exp (-g x) = Real.exp (f x) := by
    rw [← Real.exp_sub,sub_neg_eq_add,sub_add_cancel]
  simpa only [he] using hh

end Billiards.Effective

/-!
## Evaluating the flat kernel on a dyadic grid

The comparison against zero in this file is performed on the two
integer numerators of a dyadic number.
-/

namespace Billiards.Effective
open Optics.Gevrey

variable {X : Type} [Primcodable X] {f g : X → ℝ}

theorem Names.select {t : X → Bool} (ht : Computable t) (h : Names f) (k : Names g) :
    Names (fun x ↦ if t x then f x else g x) := by
  obtain ⟨P,hP,hp⟩ := h
  obtain ⟨Q,hQ,hq⟩ := k
  refine ⟨fun z ↦ cond (t z.1) (P z) (Q z),Computable.cond (ht.comp Computable.fst) hP hQ,?_⟩
  intro x n
  cases he : t x
  · simpa [he] using hq x n
  · simpa [he] using hp x n

theorem germ_sampled : Sampled germ := by
  let g (d : Number) := if isPositive d then real d else 1
  have hd : Names real := Names.dyadic Computable.id
  have hg : Names g := Names.select isPositive_comp hd Names.one
  have hp (d : Number) : 0 < g d := by
    unfold g
    split
    · exact (isPositive_iff _).mp (by assumption)
    · exact zero_lt_one
  have h := (hg.inverse hp).exponential.neg.exponential
  have hz : Names (fun _ : Number ↦ (0:ℝ)) := by
    have hs : Names (fun _ : Number ↦ real (0,0,0)) := Names.dyadic (Computable.const _)
    simpa [real] using hs
  have he : (fun d ↦ germ (real d)) =
      (fun d ↦ if isPositive d then Real.exp (-Real.exp (g d)⁻¹) else 0) := by
    funext d
    by_cases hk : 0 < real d <;> simp [germ,g,isPositive_iff,hk]
  change Names (fun d ↦ germ (real d))
  rw [he]
  exact Names.select isPositive_comp h hz

theorem neg_comp : Computable neg := (Computable.fst.comp Computable.snd).pair
  (Computable.fst.pair (Computable.snd.comp Computable.snd))

theorem density_sampled : Sampled density := by
  have h : Names (fun d ↦ germ (real d)) := germ_sampled
  have hx : Names (fun d ↦ germ (1-real d)) := by
    have hh := h.reindex (add_comp (Computable.const ((1,0,0) : Number)) neg_comp)
    simpa only [real_add,real_neg,show real (1,0,0) = 1 by simp [real],sub_eq_add_neg] using hh
  exact h.multiply hx

end Billiards.Effective
