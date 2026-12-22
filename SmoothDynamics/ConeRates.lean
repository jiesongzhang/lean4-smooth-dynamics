/-
Copyright (c) 2026 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shifted cone estimates on a connected family of trajectories

A discrepancy `v n x` is measured in a time-dependent norm and rescaled by
`exp (σ * n)`. The resulting norm `w` is the maximum of two block norms.
The expanding block realizes this maximum precisely in the expanding cone.

* `Step.of_blocks` obtains the cone test from perturbed one-step inequalities.
* `contact` uses a finite maximum and connectedness to find an orbit which
  reaches the boundary of the tube at a prescribed time.
* `Tube.separation` turns failure of uniform decay into a lower bound at
  every sufficiently large time. The parameter may vary with time.
* `Tube.improve` improves a known decay rate within a spectral gap.

The tube estimates are local. No restriction is made on the dynamics after
an orbit has left the tube, except if it later re-enters.
-/

@[expose] public section

open Filter Set Real
open scoped Topology

namespace SmoothDynamics.ConeRates

/-- A one-step test. The quantities `w` and `u` are the full norm and expanding
block norm. Primes denote the values after one step. -/
structure Step (q w u w' u' : ℝ) : Prop where
  expand : 0 < w → u = w → w < w' ∧ u' = w'
  contract : u' ≠ w' → w' ≤ q * w

/-- One-step estimates on the stable and unstable blocks imply the cone test.
A perturbation of size `κ` is allowed in both blocks. -/
theorem Step.of_blocks {l b κ S U S' U' : ℝ} (hl : 0 ≤ l)
    (hsmall : l + κ < 1) (hlarge : 1 < b - κ)
    (hs : S' ≤ l * S + κ * max S U) (hu : b * U - κ * max S U ≤ U') :
    Step (l + κ) (max S U) U (max S' U') U' := by
  have hS : S' ≤ (l + κ) * max S U := by
    rw [add_mul]
    exact hs.trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_left S U) hl) le_rfl)
  constructor
  · intro hw hU
    have h₁ : S' < max S U := hS.trans_lt (mul_lt_of_lt_one_left hw hsmall)
    have h₂ : max S U < U' := by
      apply lt_of_lt_of_le _ hu
      conv_rhs => lhs; rhs; rw [hU]
      rw [← sub_mul]
      exact lt_mul_of_one_lt_left hw hlarge
    rw [max_eq_right (h₁.trans h₂).le]
    exact ⟨h₂, rfl⟩
  · intro h
    rcases le_total S' U' with he | he
    · exact (h (max_eq_right he).symm).elim
    · rwa [max_eq_left he]

variable {X : Type*} {D : Set X} {w u v : ℕ → X → ℝ} {r q s σ η t : ℝ}

/-- Uniform exponential decay on a single parameter set. -/
def Decay (D : Set X) (v : ℕ → X → ℝ) (s : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ x ∈ D, v n x ≤ C * exp (-s * n)

theorem Decay.mono (h : Decay D v s) (ht : t ≤ s) : Decay D v t := by
  obtain ⟨C, hC, hb⟩ := h
  exact ⟨C, hC, fun n x hx => (hb n x hx).trans <| mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg ht) (Nat.cast_nonneg n))) hC.le⟩

/-- At the first time an orbit in the closed tube reaches the boundary,
it lies in the expanding cone. It must leave at the very next step.
Hence any boundary contact of a trajectory staying in the tube until
time `n` occurs exactly at time `n`. -/
theorem terminal_contact {W U : ℕ → ℝ} {j n : ℕ} (hr : 0 < r) (hq : 0 ≤ q) (hq' : q < 1)
    (h₀ : W 0 < r) (hstep : ∀ k, W k ≤ r → Step q (W k) (U k) (W (k + 1)) (U (k + 1)))
    (hstay : ∀ k ≤ n, W k ≤ r) (hj : j ≤ n) (heq : W j = r) : j = n := by
  cases j with
  | zero => exact (h₀.ne heq).elim
  | succ k =>
    have hk := hstay k (Nat.le_of_succ_le hj)
    have hc : U (k + 1) = W (k + 1) := by
      by_contra hu
      have hlt := ((hstep k hk).contract hu).trans (mul_le_mul_of_nonneg_left hk hq)
      exact heq.not_lt (hlt.trans_lt (mul_lt_of_lt_one_left hr hq'))
    refine hj.eq_or_lt.elim id fun hlt => ?_
    have hg := ((hstep (k + 1) heq.le).expand (heq.symm ▸ hr) hc).1
    exact (heq.not_lt (hg.trans_le (hstay _ hlt))).elim

/-- A connected parameter family with a central zero and a single escaping
orbit reaches the boundary at every later time. -/
theorem contact [TopologicalSpace X] (hD : IsPreconnected D)
    (hcont : ∀ n, ContinuousOn (w n) D) (hp : ∃ p ∈ D, ∀ n, w n p = 0)
    (hr : 0 < r) (hq : 0 ≤ q) (hq' : q < 1) (h₀ : ∀ x ∈ D, w 0 x < r)
    (hstep : ∀ k, ∀ x ∈ D, w k x ≤ r → Step q (w k x) (u k x) (w (k + 1) x) (u (k + 1) x))
    {N n : ℕ} (he : ∃ y ∈ D, r ≤ w N y) (hn : N ≤ n) :
    ∃ x ∈ D, w n x = r ∧ ∀ k ≤ n, w k x ≤ r := by
  obtain ⟨p, hp, hz⟩ := hp
  obtain ⟨y, hy, he⟩ := he
  have hne : (Finset.Iic n).Nonempty := Finset.nonempty_Iic
  let f := (Finset.Iic n).sup' hne w
  have hf : ContinuousOn f D := ContinuousOn.finset_sup' hne (fun i _ => hcont i)
  have fp : f p ≤ r := by
    unfold f
    rw [Finset.sup'_apply, Finset.sup'_eq_of_forall _ _ (fun j _ => hz j)]
    exact hr.le
  have fy : r ≤ f y := by
    unfold f
    rw [Finset.sup'_apply]
    exact he.trans (Finset.le_sup' (fun j => w j y) (Finset.mem_Iic.mpr hn))
  obtain ⟨x, hx, hx'⟩ := hD.intermediate_value hp hy hf (show r ∈ Icc (f p) (f y) from ⟨fp, fy⟩)
  unfold f at hx'
  rw [Finset.sup'_apply] at hx'
  have hs : ∀ k ≤ n, w k x ≤ r := fun k hk =>
    (Finset.le_sup' (fun j => w j x) (Finset.mem_Iic.mpr hk)).trans hx'.le
  obtain ⟨k, hk, heq⟩ := Finset.exists_mem_eq_sup' hne (fun j => w j x)
  have hk' : w k x = r := heq.symm.trans hx'
  have hkn := terminal_contact (W := fun j => w j x) (U := fun j => u j x) hr hq hq'
    (h₀ x hx) (fun j => hstep j x hx) hs (Finset.mem_Iic.mp hk) hk'
  exact ⟨x, hx, hkn ▸ hk', hs⟩

/-- Local input at shift `σ`. The comparison constant between the shifted
Lyapunov norm `w` and the ordinary discrepancy `v` is at most `K * exp (η*n)`.
The cone test is only required at points with `w ≤ r`. -/
structure Tube [TopologicalSpace X] (D : Set X) (v : ℕ → X → ℝ) (σ η : ℝ) where
  w : ℕ → X → ℝ
  u : ℕ → X → ℝ
  r : ℝ
  q : ℝ
  K : ℝ
  radius_pos : 0 < r
  coeff_nonneg : 0 ≤ q
  coeff_lt : q < 1
  K_pos : 0 < K
  nonneg : ∀ n, ∀ x ∈ D, 0 ≤ v n x
  lower : ∀ n : ℕ, ∀ x ∈ D, exp (σ * n) * v n x ≤ w n x
  upper : ∀ n, ∀ x ∈ D, w n x ≤ exp ((σ + η) * n) * (K * v n x)
  cont : ∀ n, ContinuousOn (w n) D
  center : ∃ p ∈ D, ∀ n, w n p = 0
  initial : ∀ x ∈ D, w 0 x < r
  step : ∀ n, ∀ x ∈ D, w n x ≤ r →
    Step q (w n x) (u n x) (w (n + 1) x) (u (n + 1) x)

namespace Tube

variable [TopologicalSpace X] (H : Tube D v σ η)

theorem norm_nonneg (n : ℕ) {x : X} (hx : x ∈ D) : 0 ≤ H.w n x :=
  (mul_nonneg (exp_pos _).le (H.nonneg n x hx)).trans (H.lower n x hx)

theorem decay_of_stay (h : ∀ n, ∀ x ∈ D, H.w n x ≤ H.r) : Decay D v σ := by
  refine ⟨H.r, H.radius_pos, ?_⟩
  intro n x hx
  rw [neg_mul, exp_neg, ← div_eq_mul_inv, le_div_iff₀' (exp_pos _)]
  exact (H.lower n x hx).trans (h n x hx)

/-- If there is no expanding block, the entire family stays in the tube. -/
theorem no_expanding (h : ∀ n, ∀ x ∈ D, H.u n x = 0) : Decay D v σ := by
  apply H.decay_of_stay
  intro n x hx
  induction n with
  | zero => exact (H.initial x hx).le
  | succ n ih =>
    by_cases he : H.u (n + 1) x = H.w (n + 1) x
    · exact he.symm.le.trans ((h _ x hx).le.trans H.radius_pos.le)
    · exact (((H.step n x hx ih).contract he).trans
        (mul_le_mul_of_nonneg_left ih H.coeff_nonneg)).trans
        (mul_lt_of_lt_one_left H.radius_pos H.coeff_lt).le

include H in
/-- Failure of uniform decay implies a lower bound at every large time,
with the loss in the exponent precisely the norm comparison tolerance. -/
theorem separation (hD : IsPreconnected D) (h : ¬ Decay D v σ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∃ x ∈ D, c * exp (-(σ + η) * n) ≤ v n x := by
  have he : ¬ ∀ k, ∀ x ∈ D, H.w k x ≤ H.r := fun hs => h (H.decay_of_stay hs)
  push Not at he
  obtain ⟨N, y, hy, he⟩ := he
  refine ⟨H.r / H.K, div_pos H.radius_pos H.K_pos, ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨x, hx, hx', _⟩ := contact hD H.cont H.center H.radius_pos H.coeff_nonneg
    H.coeff_lt H.initial H.step ⟨y, hy, he.le⟩ hn
  refine ⟨x, hx, ?_⟩
  rw [neg_mul, exp_neg, mul_inv_le_iff₀' (exp_pos _), div_le_iff₀ H.K_pos,
    mul_assoc, mul_comm (v n x)]
  exact hx'.symm.le.trans (H.upper n x hx)

end Tube

/-- A trajectory converging to the origin cannot enter a strictly expanding
forward-invariant cone once the cone test applies for the entire future. -/
theorem avoids_cone {W U : ℕ → ℝ} {n : ℕ}
    (hstep : ∀ k ≥ n, Step q (W k) (U k) (W (k + 1)) (U (k + 1)))
    (hlim : Tendsto W atTop (𝓝 0)) (hw : 0 < W n) : U n ≠ W n := by
  intro hc
  have hg : ∀ k ≥ n, W n ≤ W k ∧ U k = W k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact ⟨le_rfl, hc⟩
    | succ k hk ih =>
      have h := (hstep k hk).expand (hw.trans_le ih.1) ih.2
      exact ⟨ih.1.trans h.1.le, h.2⟩
  obtain ⟨k, hk, hk'⟩ := ((eventually_ge_atTop n).and (hlim.eventually_lt_const hw)).exists
  exact hk'.not_ge (hg k hk).1

namespace Tube

variable [TopologicalSpace X] (H : Tube D v σ η)

/-- Shift a known rate down by more than the tempering loss. The shifted
family is uniformly bounded at all times. Beyond a common index it misses
the expanding cone except at zero and contracts at the prescribed rate. -/
theorem contracting_tail (h : Decay D v s) (hgap : σ + η < s) :
    ∃ B : ℝ, 0 < B ∧ (∀ n, ∀ x ∈ D, H.w n x ≤ B) ∧
      ∀ᶠ n in atTop, ∀ x ∈ D, (0 < H.w n x → H.u n x ≠ H.w n x) ∧
        H.w (n + 1) x ≤ H.q * H.w n x := by
  obtain ⟨C, hC, hb⟩ := h
  let g := fun n : ℕ => H.K * C * exp ((σ + η - s) * n)
  have hB := mul_pos H.K_pos hC
  have hbound (n : ℕ) (x : X) (hx : x ∈ D) : H.w n x ≤ g n := by
    have he := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hb n x hx) H.K_pos.le) (exp_pos ((σ + η) * n)).le
    refine (H.upper n x hx).trans (he.trans ?_)
    unfold g
    rw [sub_mul, sub_eq_add_neg, exp_add, neg_mul]
    exact le_of_eq (by ring)
  have hneg := sub_neg.mpr hgap
  have hg : Tendsto g atTop (𝓝 0) := by
    have ht := (tendsto_exp_atBot.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg hneg)).const_mul (H.K * C)
    rw [mul_zero] at ht
    exact ht
  refine ⟨H.K * C, hB, ?_, ?_⟩
  · intro n x hx
    exact (hbound n x hx).trans (mul_le_of_le_one_right hB.le
      (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hneg.le (Nat.cast_nonneg n))))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hg.eventually_le_const H.radius_pos)
  have hstep (x : X) (hx : x ∈ D) (n : ℕ) (hn : N ≤ n) :=
    H.step n x hx ((hbound n x hx).trans (hN n hn))
  have hmiss (x : X) (hx : x ∈ D) (n : ℕ) (hn : N ≤ n) :
      0 < H.w n x → H.u n x ≠ H.w n x :=
    avoids_cone (W := fun j => H.w j x) (U := fun j => H.u j x)
      (fun j hj => hstep x hx j (hn.trans hj))
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg
        (fun k => H.norm_nonneg k hx) (fun k => hbound k x hx))
  filter_upwards [eventually_ge_atTop N] with n hn
  intro x hx
  refine ⟨hmiss x hx n hn, ?_⟩
  rcases le_or_gt (H.w (n + 1) x) 0 with hw | hw
  · exact hw.trans (mul_nonneg H.coeff_nonneg (H.norm_nonneg n hx))
  · exact (hstep x hx n hn).contract (hmiss x hx _ (Nat.le_succ_of_le hn) hw)

/-- A known rate `s` improves to `t` when the shift `σ` leaves enough room
for the tempering loss and the stable block contracts fast enough. -/
theorem improve (h : Decay D v s) (hgap : σ + η < s) (ht : σ ≤ t)
    (hq : H.q ≤ exp (σ - t)) : Decay D v t := by
  obtain ⟨B, hB, hb, htail⟩ := H.contracting_tail h hgap
  obtain ⟨N, hN⟩ := eventually_atTop.mp htail
  let C := B * exp ((t - σ) * N)
  have hC : 0 < C := mul_pos hB (exp_pos _)
  refine ⟨C, hC, ?_⟩
  intro n x hx
  have hsmall (j : ℕ) (hj : j ≤ N) : H.w j x ≤ C * exp ((σ - t) * j) := by
    apply (hb j x hx).trans
    unfold C
    rw [mul_assoc, ← exp_add]
    apply le_mul_of_one_le_right hB.le
    rw [one_le_exp_iff, ← neg_sub t σ, neg_mul, ← sub_eq_add_neg, ← mul_sub]
    exact mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr (Nat.cast_le.mpr hj))
  have hshift : H.w n x ≤ C * exp ((σ - t) * n) := by
    rcases le_total n N with hn | hn
    · exact hsmall n hn
    induction n, hn using Nat.le_induction with
    | base => exact hsmall N le_rfl
    | succ j hj ih =>
      refine (hN j hj x hx).2.trans ((mul_le_mul hq ih (H.norm_nonneg _ hx)
        (exp_pos _).le).trans ?_)
      rw [Nat.cast_add_one, mul_add, mul_one, exp_add]
      exact le_of_eq (by ring)
  apply le_of_mul_le_mul_left _ (exp_pos (σ * n))
  refine ((H.lower n x hx).trans hshift).trans ?_
  rw [sub_mul, sub_eq_add_neg, exp_add, neg_mul]
  exact le_of_eq (by ring)

/-- If all blocks expand after shifting, a faster decay rate forces all
discrepancies to vanish at a common time. -/
theorem no_contracting (h : Decay D v s) (hgap : σ + η < s)
    (hu : ∀ n, ∀ x ∈ D, H.u n x = H.w n x) :
    ∀ᶠ n in atTop, ∀ x ∈ D, v n x = 0 := by
  obtain ⟨_, _, _, htail⟩ := H.contracting_tail h hgap
  filter_upwards [htail] with n hn
  intro x hx
  apply le_antisymm _ (H.nonneg n x hx)
  by_contra! hv
  exact (hn x hx).1 ((mul_pos (exp_pos _) hv).trans_le (H.lower n x hx)) (hu _ x hx)

/-- Injectivity of the dynamics propagates the vanishing back to time zero. -/
theorem agreement (h : Decay D v s) (hgap : σ + η < s)
    (hu : ∀ n, ∀ x ∈ D, H.u n x = H.w n x)
    (hback : ∀ n, ∀ x ∈ D, v n x = 0 → v 0 x = 0) : ∀ x ∈ D, v 0 x = 0 := by
  obtain ⟨n, hn⟩ := (H.no_contracting h hgap hu).exists
  exact fun x hx => hback n x hx (hn x hx)

end Tube

section Perturbation

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {l b κ M α a : ℝ}

/-- A perturbation in the product norm controls both blocks, including
a lower bound in the expanding block. The reference images `S` and `U`
may come from different linear maps at each step. -/
theorem Step.of_perturbation {z z' : E × F} {S : E} {U : F}
    (hl : 0 ≤ l) (hsmall : l + κ < 1) (hlarge : 1 < b - κ)
    (hs : ‖S‖ ≤ l * ‖z.1‖) (hu : b * ‖z.2‖ ≤ ‖U‖)
    (he : ‖z' - (S, U)‖ ≤ κ * ‖z‖) :
    Step (l + κ) ‖z‖ ‖z.2‖ ‖z'‖ ‖z'.2‖ := by
  have h₁ : ‖z'.1 - S‖ ≤ κ * ‖z‖ := (norm_fst_le (z' - (S, U))).trans he
  have h₂ : ‖z'.2 - U‖ ≤ κ * ‖z‖ := (norm_snd_le (z' - (S, U))).trans he
  rw [Prod.norm_def z, Prod.norm_def z']
  apply Step.of_blocks hl hsmall hlarge
  · rw [← Prod.norm_def z, add_comm]
    exact (norm_le_norm_sub_add z'.1 S).trans (add_le_add h₁ hs)
  · rw [← Prod.norm_def z, sub_le_iff_le_add, add_comm]
    rw [norm_sub_rev] at h₂
    exact hu.trans ((norm_le_norm_sub_add U z'.2).trans (add_le_add h₂ le_rfl))

/-- Choose the size of a tube for a prescribed perturbation budget. -/
theorem small_radius (M : ℝ) (hα : 0 < α) (hκ : 0 < κ) :
    ∃ r : ℝ, 0 < r ∧ M * (r + r) ^ α < κ := by
  have hi : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have ht := ((hi.add hi).rpow_const (p := α) (Or.inr hα.le)).const_mul M
  rw [add_zero, Real.zero_rpow hα.ne', mul_zero] at ht
  have hpos : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  exact (hpos.and (ht.eventually_lt_const hκ)).exists

/-- Inside the shifted tube the discrepancy and the base error decay at
the slower of the two rates. A Hölder power compensates for tempering.
Here `d` is the prefactor of the base error and `V` the unscaled discrepancy. -/
theorem tube_error {d V : ℝ} (n : ℕ) (hM : 0 ≤ M) (hα : 0 ≤ α)
    (ht : η ≤ min a σ * α) (hd : 0 ≤ d) (hdr : d ≤ r)
    (hv : 0 ≤ V) (hvr : exp (σ * n) * V ≤ r) :
    M * exp (η * n) * (d * exp (-a * n) + V) ^ α ≤ M * (r + r) ^ α := by
  have hr := hd.trans hdr
  let ρ := min a σ
  have he {c : ℝ} (hc : ρ ≤ c) : exp (-c * n) ≤ exp (-ρ * n) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hc) n.cast_nonneg)
  have hv' : V ≤ r * exp (-σ * n) := by
    rwa [neg_mul, exp_neg, ← div_eq_mul_inv, le_div_iff₀' (exp_pos _)]
  have hs : d * exp (-a * n) + V ≤ (r + r) * exp (-ρ * n) := by
    rw [add_mul]
    exact add_le_add (mul_le_mul hdr (he (min_le_left _ _)) (exp_pos _).le hr)
      (hv'.trans (mul_le_mul_of_nonneg_left (he (min_le_right _ _)) hr))
  have hdecay : exp (η * n) * exp ((-ρ * n) * α) ≤ 1 := by
    rw [← exp_add, exp_le_one_iff, show η * n + -ρ * n * α = (η - ρ * α) * n by ring]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) n.cast_nonneg
  refine (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (add_nonneg (mul_nonneg hd (exp_pos _).le) hv) hs hα)
    (mul_nonneg hM (exp_pos _).le)).trans ?_
  rw [Real.mul_rpow (add_nonneg hr hr) (exp_pos _).le, ← Real.exp_mul]
  calc
    _ = M * (r + r) ^ α * (exp (η * n) * exp ((-ρ * n) * α)) := by ring
    _ ≤ _ := mul_le_of_le_one_right (mul_nonneg hM (Real.rpow_nonneg (add_nonneg hr hr) _)) hdecay

/-- Construct a connected tube from perturbed block dynamics on a neighbourhood.
The vectors `z` are expressed in shifted coordinates. The input on the
perturbation is a Hölder remainder in the *ordinary* discrepancy `v` and
base offset `d x * exp (-a*n)`, with loss `M * exp (η*n)` in the moving norms.
No fixed small-error or cone hypothesis is needed. -/
theorem exists_tube [TopologicalSpace X] [LocallyConnectedSpace X]
    {p : X} {d : X → ℝ} {K : ℝ} {z : ℕ → X → E × F}
    (L : ℕ → E → E) (B : ℕ → F → F)
    (hD : D ∈ 𝓝 p) (hd : ContinuousAt d p) (hd₀ : d p = 0) (hd' : ∀ x ∈ D, 0 ≤ d x)
    (hz : ∀ n, ContinuousOn (z n) D) (hz₀ : ∀ n, z n p = 0)
    (hM : 0 ≤ M) (hK : 0 < K) (hα : 0 < α) (ht : η ≤ min a σ * α)
    (hl : 0 ≤ l) (hκ : 0 < κ) (hsmall : l + κ < 1) (hlarge : 1 < b - κ)
    (hs : ∀ n y, ‖L n y‖ ≤ l * ‖y‖) (hu : ∀ n y, b * ‖y‖ ≤ ‖B n y‖)
    (hv : ∀ n, ∀ x ∈ D, 0 ≤ v n x)
    (hlo : ∀ n : ℕ, ∀ x ∈ D, exp (σ * n) * v n x ≤ ‖z n x‖)
    (hhi : ∀ n, ∀ x ∈ D, ‖z n x‖ ≤ exp ((σ + η) * n) * (K * v n x))
    (he : ∀ n, ∀ x ∈ D, ‖z (n + 1) x - (L n (z n x).1, B n (z n x).2)‖ ≤
      M * exp (η * n) * (d x * exp (-a * n) + v n x) ^ α * ‖z n x‖) :
    ∃ U ∈ 𝓝 p, U ⊆ D ∧ IsPreconnected U ∧ ∃ H : Tube U v σ η,
      H.q = l + κ ∧ H.w = (fun n x => ‖z n x‖) ∧ H.u = (fun n x => ‖(z n x).2‖) := by
  obtain ⟨R, hR, herr⟩ := small_radius M hα hκ
  have hdist : ∀ᶠ x in 𝓝 p, d x < R :=
    hd.eventually_lt continuousAt_const (hd₀.trans_lt hR)
  have hinit : ∀ᶠ x in 𝓝 p, ‖z 0 x‖ < R :=
    ((hz 0).continuousAt hD).norm.eventually_lt continuousAt_const (by simpa [hz₀] using hR)
  let V := {x | x ∈ D ∧ d x < R ∧ ‖z 0 x‖ < R}
  have hV : V ∈ 𝓝 p := inter_mem hD (hdist.and hinit)
  let U := connectedComponentIn V p
  have hU : U ∈ 𝓝 p := connectedComponentIn_mem_nhds hV
  have hUV : U ⊆ V := connectedComponentIn_subset _ _
  have hUD : U ⊆ D := fun _ hx => (hUV hx).1
  have hstep (n : ℕ) (x : X) (hx : x ∈ U) (hr : ‖z n x‖ ≤ R) :
      Step (l + κ) ‖z n x‖ ‖(z n x).2‖ ‖z (n + 1) x‖ ‖(z (n + 1) x).2‖ := by
    have hx' := hUD hx
    have hbound := tube_error n hM hα.le ht (hd' x hx') (hUV hx).2.1.le
      (hv n x hx') ((hlo n x hx').trans hr)
    exact Step.of_perturbation hl hsmall hlarge (hs n _) (hu n _)
      ((he n x hx').trans (mul_le_mul_of_nonneg_right (hbound.trans herr.le) (norm_nonneg _)))
  refine ⟨U, hU, hUD, isPreconnected_connectedComponentIn, ?_⟩
  let H : Tube U v σ η := {
    w := fun n x => ‖z n x‖
    u := fun n x => ‖(z n x).2‖
    r := R
    q := l + κ
    K := K
    radius_pos := hR
    coeff_nonneg := add_nonneg hl hκ.le
    coeff_lt := hsmall
    K_pos := hK
    nonneg := fun n x hx => hv n x (hUD hx)
    lower := fun n x hx => hlo n x (hUD hx)
    upper := fun n x hx => hhi n x (hUD hx)
    cont := fun n => (hz n).norm.mono hUD
    center := ⟨p, mem_of_mem_nhds hU, fun n => by simp [hz₀]⟩
    initial := fun _ hx => (hUV hx).2.2
    step := hstep }
  exact ⟨H, rfl, rfl, rfl⟩

end Perturbation

end SmoothDynamics.ConeRates
