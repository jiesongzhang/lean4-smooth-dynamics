/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.HigherChainRule
public import SmoothDynamics.RankOne.ChainRule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The principal term in higher derivatives of a composition

Apply the Faà di Bruno formula to `(b ∘ v) ∘ c`. A top derivative of `v`
requires the partition into singletons in the outer sum and the partition
with one block in the inner sum. Both are unique, so the coefficient of
this term is at most `‖Db‖ ‖Dc‖^r`, without a combinatorial factor.
The remaining terms carry an exponent at most `(r - 2 θ) / (r - θ)`.
-/

@[expose] public section

open scoped ContDiff

namespace SmoothDynamics.RankOne

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

private theorem partition_exponent {n r : ℕ} {θ : ℝ} (p : OrderedFinpartition n)
    (hn : 0 < n) (hnr : n ≤ r) (hθ₀ : 0 ≤ θ) (hθ : θ < 1)
    (hrest : ¬(n = r ∧ p.length = 1)) :
    ∑ i, ((p.partSize i : ℝ) - θ) / (r - θ) ≤ ((r : ℝ) - 2 * θ) / (r - θ) := by
  have hr : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r from hn.trans_le hnr)
  have hs : ∑ i, (p.partSize i : ℝ) = n := by exact_mod_cast sum_of_parts p
  rw [← Finset.sum_div, Finset.sum_sub_distrib, hs, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr (hθ.le.trans hr))
  have hp := p.length_pos hn
  rcases eq_or_lt_of_le hnr with h | h
  · have hl : (2 : ℝ) ≤ p.length := by exact_mod_cast (show 2 ≤ p.length by omega)
    exact sub_le_sub (Nat.cast_le.mpr h.le) (mul_le_mul_of_nonneg_right hl hθ₀)
  · have hl : (1 : ℝ) ≤ p.length := by exact_mod_cast (show 1 ≤ p.length from hp)
    have hgap : (n : ℝ) + 1 ≤ r := by exact_mod_cast (show n + 1 ≤ r from h)
    linarith only [hgap, hθ, mul_le_mul_of_nonneg_right hl hθ₀]

/-- A uniform coefficient for the terms of the inner composition. -/
noncomputable def innerCost (r : ℕ) (U : ℝ) (j : ℕ) : ℝ :=
  ∑ _ : OrderedFinpartition j, U * U ^ r

theorem innerCost_nonneg (r j : ℕ) {U : ℝ} (hU : 0 ≤ U) : 0 ≤ innerCost r U j :=
  Finset.sum_nonneg fun _ _ => mul_nonneg hU (pow_nonneg hU r)

private theorem inner_composition {n r : ℕ} {θ U a M A : ℝ}
    {v : E → F} {b : F → G} {x : E}
    (hn : 0 < n) (hnr : n ≤ r) (hθ₀ : 0 ≤ θ) (hθ : θ < 1)
    (hU : 1 ≤ U) (ha : 0 ≤ a) (hA : 0 ≤ A) (hprincipal : n = r → M * a ≤ A)
    (hv : ContDiffAt ℝ ∞ v x) (hb : ContDiffAt ℝ ∞ b (v x))
    (hM : ‖iteratedFDeriv ℝ 1 b (v x)‖ ≤ M)
    (hhigh : ‖iteratedFDeriv ℝ r v x‖ ≤ a)
    (hbound : ∀ j, 0 < j → j ≤ r → ‖iteratedFDeriv ℝ j b (v x)‖ ≤ U)
    (hinter : ∀ j, 0 < j → j ≤ r →
      ‖iteratedFDeriv ℝ j v x‖ ≤ U * (1 + a) ^ (((j : ℝ) - θ) / (r - θ))) :
    ‖iteratedFDeriv ℝ n (b ∘ v) x‖ ≤
      A + innerCost r U n * (1 + a) ^ (((r : ℝ) - 2 * θ) / (r - θ)) := by
  have hU₀ := zero_le_one.trans hU
  have hP : 0 < 1 + a := by positivity
  refine (chain_rule_norm_sum n hb hv).trans ?_
  unfold innerCost
  rw [Finset.sum_mul]
  refine sum_one_principal (fun p : OrderedFinpartition n => n = r ∧ p.length = 1) hA
    (fun p q hp hq => one_part_unique p q hp.2 hq.2) ?_ ?_
  · rintro p ⟨hn', hp⟩
    have hprod : (∏ i, ‖iteratedFDeriv ℝ (p.partSize i) v x‖) = ‖iteratedFDeriv ℝ r v x‖ := by
      have hs : ∀ i, p.partSize i = r := fun i => (one_part p hp i).trans hn'
      calc
        _ = ∏ _ : Fin p.length, ‖iteratedFDeriv ℝ r v x‖ := by
          refine Finset.prod_congr rfl fun i _ => ?_
          exact congrArg (fun j => ‖iteratedFDeriv ℝ j v x‖) (hs i)
        _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hp, pow_one]
    rw [hprod, hp]
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    exact (mul_le_mul hM hhigh (norm_nonneg _)
      ((norm_nonneg (iteratedFDeriv ℝ 1 b (v x))).trans hM)).trans (hprincipal hn')
  intro p hp
  have hprod := interpolation_product_bound Finset.univ
    (fun i => ‖iteratedFDeriv ℝ (p.partSize i) v x‖) (fun _ => U)
    (fun i => ((p.partSize i : ℝ) - θ) / (r - θ)) ha
    (fun _ _ => norm_nonneg _) (fun i _ => hinter _ (p.partSize_pos i)
      ((p.partSize_le i).trans hnr))
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod
  have hpow := Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right ha)
    (partition_exponent p hn hnr hθ₀ hθ hp)
  rw [mul_assoc]
  exact mul_le_mul (hbound _ (p.length_pos hn) (p.length_le.trans hnr))
    (hprod.trans (mul_le_mul (pow_le_pow_right₀ hU (p.length_le.trans hnr)) hpow
      (Real.rpow_nonneg hP.le _) (pow_nonneg hU₀ _)))
    (Finset.prod_nonneg fun _ _ => norm_nonneg _) hU₀

/-- A coefficient for all lower-order terms. The number of partitions
depends only on the order and is independent of the domain dimension. -/
noncomputable def compositionCost (r : ℕ) (U : ℝ) : ℝ :=
  ∑ p : OrderedFinpartition r, innerCost r U p.length * U ^ r

theorem compositionCost_nonneg (r : ℕ) {U : ℝ} (hU : 0 ≤ U) : 0 ≤ compositionCost r U :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (innerCost_nonneg _ _ hU) (pow_nonneg hU _)

/-- Separate the exact top-order coefficient when precomposing by a
contraction. The bounds `R j` apply to the lower derivatives and also
allow an additive remainder at order `r`. -/
theorem source_composition_bound {r : ℕ} {q U A : ℝ} (R : ℕ → ℝ)
    {v : E → F} {c : E → E} {x : E}
    (hr : 0 < r) (hU : 1 ≤ U) (hA : 0 ≤ A)
    (hc : ContDiffAt ℝ ∞ c x) (hv : ContDiffAt ℝ ∞ v (c x))
    (hq : ‖iteratedFDeriv ℝ 1 c x‖ ≤ q)
    (hcnd : ∀ j, 0 < j → j ≤ r → ‖iteratedFDeriv ℝ j c x‖ ≤ U)
    (htop : ‖iteratedFDeriv ℝ r v (c x)‖ ≤ A + R r)
    (hlow : ∀ j, 0 < j → j < r → ‖iteratedFDeriv ℝ j v (c x)‖ ≤ R j)
    (hR : 0 ≤ R r) :
    ‖iteratedFDeriv ℝ r (v ∘ c) x‖ ≤
      A * q ^ r + ∑ p : OrderedFinpartition r, R p.length * U ^ r := by
  have hq₀ := (norm_nonneg (iteratedFDeriv ℝ 1 c x)).trans hq
  have hprod (p : OrderedFinpartition r) :
      (∏ i, ‖iteratedFDeriv ℝ (p.partSize i) c x‖) ≤ U ^ r := by
    calc
      _ ≤ ∏ _ : Fin p.length, U :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
          (fun i _ => hcnd _ (p.partSize_pos i) (p.partSize_le i))
      _ = U ^ p.length := by simp
      _ ≤ U ^ r := pow_le_pow_right₀ hU p.length_le
  refine (chain_rule_norm_sum r hv hc).trans ?_
  refine sum_one_principal (fun p : OrderedFinpartition r => p.length = r)
    (mul_nonneg hA (pow_nonneg hq₀ _))
    (fun p d hp hd => (full_partition p hp).trans (full_partition d hd).symm)
    ?_ ?_
  · intro p hp
    have hqpow : (∏ i, ‖iteratedFDeriv ℝ (p.partSize i) c x‖) ≤ q ^ r := by
      rw [full_partition p hp]
      change (∏ _ : Fin r, ‖iteratedFDeriv ℝ 1 c x‖) ≤ q ^ r
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_pow_left₀ (norm_nonneg _) hq r
    have hmain : ‖iteratedFDeriv ℝ p.length v (c x)‖ ≤ A + R p.length := by
      rw [hp]
      exact htop
    have hrm : 0 ≤ R p.length := by rw [hp]; exact hR
    refine (mul_le_mul_of_nonneg_right hmain
      (Finset.prod_nonneg fun _ _ => norm_nonneg _)).trans ?_
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hqpow hA)
      (mul_le_mul_of_nonneg_left (hprod p) hrm)
  intro p hp
  have hsub := hlow p.length (p.length_pos hr) (lt_of_le_of_ne p.length_le hp)
  exact mul_le_mul hsub (hprod p) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    ((norm_nonneg (iteratedFDeriv ℝ p.length v (c x))).trans hsub)

/-- The actual chain-rule estimate for a triple composition. The factor
of `a` in the principal term is exactly `M q^r`. The inputs on `v` are the
top derivative estimate and the interpolated derivative estimates. -/
theorem triple_composition_bound {r : ℕ} {θ U a M q : ℝ}
    {v : E → F} {b : F → G} {c : E → E} {x : E}
    (hr : 0 < r) (hθ₀ : 0 ≤ θ) (hθ : θ < 1) (hU : 1 ≤ U) (ha : 0 ≤ a)
    (hc : ContDiffAt ℝ ∞ c x) (hv : ContDiffAt ℝ ∞ v (c x))
    (hb : ContDiffAt ℝ ∞ b (v (c x)))
    (hM : ‖iteratedFDeriv ℝ 1 b (v (c x))‖ ≤ M)
    (hq : ‖iteratedFDeriv ℝ 1 c x‖ ≤ q)
    (hhigh : ‖iteratedFDeriv ℝ r v (c x)‖ ≤ a)
    (hbnd : ∀ j, 0 < j → j ≤ r → ‖iteratedFDeriv ℝ j b (v (c x))‖ ≤ U)
    (hcnd : ∀ j, 0 < j → j ≤ r → ‖iteratedFDeriv ℝ j c x‖ ≤ U)
    (hinter : ∀ j, 0 < j → j ≤ r →
      ‖iteratedFDeriv ℝ j v (c x)‖ ≤ U * (1 + a) ^ (((j : ℝ) - θ) / (r - θ))) :
    ‖iteratedFDeriv ℝ r (b ∘ v ∘ c) x‖ ≤
      M * q ^ r * a + compositionCost r U * (1 + a) ^ (((r : ℝ) - 2 * θ) / (r - θ)) := by
  have hU₀ := zero_le_one.trans hU
  have hM₀ := (norm_nonneg (iteratedFDeriv ℝ 1 b (v (c x)))).trans hM
  let V := (1 + a) ^ (((r : ℝ) - 2 * θ) / (r - θ))
  have hV : 0 ≤ V := Real.rpow_nonneg (by positivity) _
  have htop := inner_composition hr le_rfl hθ₀ hθ hU ha
    (mul_nonneg hM₀ ha) (fun _ => le_rfl) hv hb hM hhigh hbnd hinter
  have hlow : ∀ j, 0 < j → j < r →
      ‖iteratedFDeriv ℝ j (b ∘ v) (c x)‖ ≤ innerCost r U j * V := by
    intro j hj hjr
    have h := inner_composition hj hjr.le hθ₀ hθ hU ha le_rfl
      (fun heq => (hjr.ne heq).elim) hv hb hM hhigh hbnd hinter
    rw [zero_add] at h
    exact h
  refine (source_composition_bound (fun j => innerCost r U j * V) hr hU
    (mul_nonneg hM₀ ha) hc (hb.comp _ hv) hq hcnd htop hlow
    (mul_nonneg (innerCost_nonneg _ _ hU₀) hV)).trans ?_
  unfold compositionCost
  rw [mul_right_comm M a, Finset.sum_mul]
  refine add_le_add le_rfl (Finset.sum_le_sum ?_)
  intro p _
  exact le_of_eq (mul_right_comm (innerCost r U p.length) V (U ^ r))

end SmoothDynamics.RankOne
