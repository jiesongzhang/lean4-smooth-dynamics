/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.JetLimit
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Tactic.Ring

/-!
# Smoothness of the limit in Lemma 2.2

The bounds here are local to an open return chart. The key input is an
estimate on the derivatives of the Taylor error along iterates, before
applying inverse powers of the jet. We bound the transported derivatives,
sum the resulting series on the chart, and identify its sum with the
difference between the initial coordinate and the pointwise limit in (2.3).

The finite-order version requires only estimates through the given order.
The argument for the series is local and allows disconnected open sets.
-/

@[expose] public section

open Filter Function
open scoped Topology ContDiff

namespace SmoothDynamics.RankOne

universe uE

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}

/-- Termwise differentiation on an open set, assuming summable uniform
bounds for the terms and first derivatives there. -/
theorem hasFDerivAt_tsum_on_of_bounds
    {V : Type uE} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {g : ℕ → E → V} {a b : ℕ → ℝ} (hS : IsOpen S)
    (hg : ∀ n, DifferentiableOn ℝ (g n) S) (ha : Summable a) (hb : Summable b)
    (hval : ∀ n x, x ∈ S → ‖g n x‖ ≤ a n)
    (hder : ∀ n x, x ∈ S → ‖fderiv ℝ (g n) x‖ ≤ b n)
    {x : E} (hx : x ∈ S) :
    HasFDerivAt (fun y => ∑' n, g n y) (∑' n, fderiv ℝ (g n) x) x := by
  have h := tendstoUniformlyOn_tsum (f := fun n => fderiv ℝ (g n)) hb hder
  refine hasFDerivAt_of_tendstoUniformlyOn
    (f := fun t : Finset ℕ => fun y => ∑ n ∈ t, g n y) hS h ?_ ?_ hx
  · intro t y hy
    exact HasFDerivAt.fun_sum fun i _ =>
      ((hg i y hy).differentiableAt (hS.mem_nhds hy)).hasFDerivAt
  · intro y hy
    have hy' : Summable (fun n => g n y) :=
      .of_norm_bounded ha fun n => hval n y hy
    exact hy'.hasSum

/-- A local finite-order series theorem. Passing from a function to its
derivative shifts the majorants by one order. -/
theorem contDiffOn_tsum_of_bounds (hS : IsOpen S) (m : ℕ) :
    ∀ {V : Type uE} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      {g : ℕ → E → V} {b : ℕ → ℕ → ℝ},
      (∀ n, ContDiffOn ℝ m (g n) S) →
      (∀ k ≤ m, Summable (b k)) →
      (∀ k ≤ m, ∀ n x, x ∈ S → ‖iteratedFDeriv ℝ k (g n) x‖ ≤ b k n) →
      ContDiffOn ℝ m (fun x => ∑' n, g n x) S := by
  induction m with
  | zero =>
    intro V _ _ _ g b hg hb hbd
    rw [Nat.cast_zero, contDiffOn_zero]
    refine continuousOn_tsum (fun n => (hg n).continuousOn) (hb 0 le_rfl) ?_
    intro n x hx
    simpa only [norm_iteratedFDeriv_zero] using hbd 0 le_rfl n x hx
  | succ m ih =>
    intro V _ _ _ g b hg hb hbd
    rw [Nat.cast_succ] at hg ⊢
    have hstep (n : ℕ) := (contDiffOn_succ_iff_fderiv_of_isOpen hS).mp (hg n)
    rw [contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hS.uniqueDiffOn]
    refine ⟨by simp, (fun x => ∑' n, fderiv ℝ (g n) x), ?_, ?_⟩
    · refine ih (g := fun n => fderiv ℝ (g n)) (b := fun k => b (k + 1))
        (fun n => (hstep n).2.2) (fun k hk => hb _ (Nat.succ_le_succ hk)) ?_
      intro k hk n x hx
      rw [norm_iteratedFDeriv_fderiv]
      exact hbd _ (Nat.succ_le_succ hk) n x hx
    · intro x hx
      have h0 := Nat.zero_le (m + 1)
      have h1 := Nat.succ_le_succ (Nat.zero_le m)
      refine (hasFDerivAt_tsum_on_of_bounds hS (fun n => (hstep n).1)
        (hb 0 h0) (hb 1 h1) ?_ ?_ hx).hasFDerivWithinAt
      · intro n y hy
        simpa only [norm_iteratedFDeriv_zero] using hbd 0 h0 n y hy
      · intro n y hy
        simpa only [norm_iteratedFDeriv_one] using hbd 1 h1 n y hy

variable {V : Type uE} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {f : E → E} {T : V ≃L[ℝ] V} {u J : E → V}

/-- The untransported one-step Taylor error, evaluated at the `n`th iterate. -/
def jetTaylorError (f : E → E) (T : V ≃L[ℝ] V) (u : E → V) (n : ℕ) (x : E) : V :=
  T (u (f^[n] x)) - u (f (f^[n] x))

/-- Sign chosen so the series has sum `u - J`. -/
def jetIncrement (f : E → E) (T : V ≃L[ℝ] V) (u : E → V) (n : ℕ) (x : E) : V :=
  jetApprox f T u n x - jetApprox f T u (n + 1) x

/-- Return charts need only be forward invariant. -/
theorem jetApprox_contDiffOn (T : V ≃L[ℝ] V) {m : ℕ∞ω}
    (hf : ContDiffOn ℝ m f S) (hmap : Set.MapsTo f S S) (hu : ContDiffOn ℝ m u S)
    (n : ℕ) : ContDiffOn ℝ m (jetApprox f T u n) S := by
  induction n with
  | zero => exact hu
  | succ n ih =>
    refine (T.symm.contDiff.comp_contDiffOn (ih.comp hf hmap)).congr ?_
    intro x _
    change jetApprox f T u (n + 1) x = T.symm (jetApprox f T u n (f x))
    rw [← jetApprox_shift f T u n x, T.symm_apply_apply]

private theorem jetPower_apply (T : V ≃L[ℝ] V) (n : ℕ) (v : V) :
    (T ^ n) v = (T : V → V)^[n] v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, iterate_succ_apply]
    exact ih (T v)

variable {C s r : ℝ}

/-- The linear inverse can be pulled through every derivative. Thus a
single spectral gap works for all derivative orders. -/
theorem jetIncrement_derivative_le (hC : 0 ≤ C) (hs : 0 ≤ s)
    (hinv : ∀ n v, ‖(T.symm : V → V)^[n] v‖ ≤ C * s ^ n * ‖v‖)
    {k n : ℕ} {x : E} {D : ℝ}
    (hdef : ‖iteratedFDeriv ℝ k (jetTaylorError f T u n) x‖ ≤ D * r ^ n) :
    ‖iteratedFDeriv ℝ k (jetIncrement f T u n) x‖ ≤ C * s * D * (s * r) ^ n := by
  let L : V ≃L[ℝ] V := T.symm ^ (n + 1)
  have he : jetIncrement f T u n = L ∘ jetTaylorError f T u n := by
    funext z
    change _ = (T.symm ^ (n + 1)) (jetTaylorError f T u n z)
    rw [jetPower_apply]
    exact jetApprox_sub_succ f T u n z
  have hpos := mul_nonneg hC (pow_nonneg hs (n + 1))
  have hL : ‖L.toContinuousLinearMap‖ ≤ C * s ^ (n + 1) := by
    apply ContinuousLinearMap.opNorm_le_bound _ hpos
    intro z
    change ‖(T.symm ^ (n + 1)) z‖ ≤ _
    rw [jetPower_apply]
    exact hinv _ _
  rw [he, ContinuousLinearEquiv.iteratedFDeriv_comp_left]
  refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
    ((mul_le_mul hL hdef (norm_nonneg _) hpos).trans_eq ?_)
  rw [pow_succ, mul_pow]
  ring

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Identify the sum of the corrections by telescoping and uniqueness of limits. -/
theorem IsJetLimit.tsum_increment (hJ : IsJetLimit f T u J) {x : E}
    (hsum : Summable (fun n => jetIncrement f T u n x)) :
    (∑' n, jetIncrement f T u n x) = u x - J x := by
  have hu : Tendsto (fun n => u x - jetApprox f T u n x) atTop (𝓝 (u x - J x)) :=
    tendsto_const_nhds.sub (hJ x)
  have ht : Tendsto (fun n => ∑ k ∈ Finset.range n, jetIncrement f T u k x)
      atTop (𝓝 (u x - J x)) := by
    refine hu.congr' (Eventually.of_forall fun n => ?_)
    exact (Finset.sum_range_sub' (fun j => jetApprox f T u j x) n).symm
  exact tendsto_nhds_unique hsum.hasSum.tendsto_sum_nat ht

variable [CompleteSpace V] {D : ℕ → ℝ}

/-- The limit is smooth to any finite order for which the untransported
Taylor error obeys the geometric estimates of Lemma 2.2. -/
theorem IsJetLimit.contDiffOn_nat (hJ : IsJetLimit f T u J) (m : ℕ) (hS : IsOpen S)
    (hf : ContDiffOn ℝ m f S) (hmap : Set.MapsTo f S S) (hu : ContDiffOn ℝ m u S)
    (hC : 0 ≤ C) (hs : 0 ≤ s) (hr : 0 ≤ r) (hgap : s * r < 1)
    (hinv : ∀ n v, ‖(T.symm : V → V)^[n] v‖ ≤ C * s ^ n * ‖v‖)
    (hdef : ∀ k ≤ m, ∀ n x, x ∈ S →
      ‖iteratedFDeriv ℝ k (jetTaylorError f T u n) x‖ ≤ D k * r ^ n) :
    ContDiffOn ℝ m J S := by
  let b : ℕ → ℕ → ℝ := fun k n => C * s * D k * (s * r) ^ n
  have hb (k : ℕ) : Summable (b k) :=
    ((hasSum_geometric_of_lt_one (mul_nonneg hs hr) hgap).mul_left (C * s * D k)).summable
  have hA := jetApprox_contDiffOn T hf hmap hu
  have hinc (n : ℕ) : ContDiffOn ℝ m (jetIncrement f T u n) S :=
    (hA n).sub (hA (n + 1))
  have hbd (k : ℕ) (hk : k ≤ m) (n : ℕ) (x : E) (hx : x ∈ S) :
      ‖iteratedFDeriv ℝ k (jetIncrement f T u n) x‖ ≤ b k n :=
    jetIncrement_derivative_le hC hs hinv (hdef k hk n x hx)
  have hsum := contDiffOn_tsum_of_bounds hS m (b := b) hinc (fun k _ => hb k) hbd
  refine (hu.sub hsum).congr ?_
  intro x hx
  have hx' : Summable (fun n => jetIncrement f T u n x) := by
    refine .of_norm_bounded (hb 0) (fun n => ?_)
    simpa only [norm_iteratedFDeriv_zero] using hbd 0 (Nat.zero_le _) n x hx
  change J x = u x - ∑' n, jetIncrement f T u n x
  rw [hJ.tsum_increment hx', sub_sub_cancel]

/-- The same contraction ratio with a different constant at each derivative
order gives a smooth limit on the open chart. -/
theorem IsJetLimit.contDiffOn (hJ : IsJetLimit f T u J) (hS : IsOpen S)
    (hf : ContDiffOn ℝ ∞ f S) (hmap : Set.MapsTo f S S) (hu : ContDiffOn ℝ ∞ u S)
    (hC : 0 ≤ C) (hs : 0 ≤ s) (hr : 0 ≤ r) (hgap : s * r < 1)
    (hinv : ∀ n v, ‖(T.symm : V → V)^[n] v‖ ≤ C * s ^ n * ‖v‖)
    (hdef : ∀ k n x, x ∈ S →
      ‖iteratedFDeriv ℝ k (jetTaylorError f T u n) x‖ ≤ D k * r ^ n) :
    ContDiffOn ℝ ∞ J S := by
  refine contDiffOn_infty.mpr fun m => ?_
  exact hJ.contDiffOn_nat m hS (contDiffOn_infty.mp hf m) hmap (contDiffOn_infty.mp hu m)
    hC hs hr hgap hinv (D := D) (fun k _ => hdef k)

end SmoothDynamics.RankOne
