/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Ring

/-!
# Renormalizing a contracting return

In Lemma 2.2, `u` is the projected column of monomials, `f` the return and `T`
the restriction of its jet to the selected spectral subspace. We work with
abstract maps. From bounds on inverse growth and on the Taylor defect along
each orbit we prove pointwise convergence in (2.3), a geometric error estimate,
equivariance, and compatibility with a change of charts satisfying its own
defect bound. This does not assume that the limiting map already exists.

The geometric argument here does not construct the spectral subspace or
establish smooth convergence. Local injectivity is an explicit hypothesis
in the extension to the entire leaf.
-/

@[expose] public section

open Filter Function
open scoped Topology

namespace SmoothDynamics.RankOne

variable {X V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The approximants in (2.3). The inverse is iterated only on the selected
spectral subspace. -/
def jetApprox (f : X → X) (T : V ≃L[ℝ] V) (u : X → V) (n : ℕ) (x : X) : V :=
  (T.symm : V → V)^[n] (u (f^[n] x))

/-- Pointwise convergence of the renormalized approximants. -/
def IsJetLimit (f : X → X) (T : V ≃L[ℝ] V) (u J : X → V) : Prop :=
  ∀ x, Tendsto (fun n => jetApprox f T u n x) atTop (𝓝 (J x))

private theorem jet_iterate_sub (T : V ≃L[ℝ] V) (n : ℕ) (a b : V) :
    (T : V → V)^[n] (a - b) = (T : V → V)^[n] a - (T : V → V)^[n] b := by
  have h : Semiconj₂ T (· - ·) (· - ·) := fun v w => map_sub T v w
  exact h.iterate n a b

/-- A consecutive difference is the transported error in one return. -/
theorem jetApprox_sub_succ (f : X → X) (T : V ≃L[ℝ] V) (u : X → V) (n : ℕ) (x : X) :
    jetApprox f T u n x - jetApprox f T u (n + 1) x =
      (T.symm : V → V)^[n + 1] (T (u (f^[n] x)) - u (f (f^[n] x))) := by
  unfold jetApprox
  rw [jet_iterate_sub, iterate_succ_apply (T.symm : V → V) n (T (u (f^[n] x))),
    T.symm_apply_apply, iterate_succ_apply' f n x]

/-- The shift of the approximation sequence encodes the conjugacy equation. -/
theorem jetApprox_shift (f : X → X) (T : V ≃L[ℝ] V) (u : X → V) (n : ℕ) (x : X) :
    T (jetApprox f T u (n + 1) x) = jetApprox f T u n (f x) := by
  unfold jetApprox
  rw [iterate_succ_apply' (T.symm : V → V), T.apply_symm_apply, iterate_succ_apply f]

variable {f : X → X} {T : V ≃L[ℝ] V} {u J : X → V} {C s D r : ℝ}

/-- Growth of the inverse by `s` and decay of the defect by `r` leave the
ratio `s * r` for consecutive increments. -/
theorem jetApprox_dist_succ_le (hC : 0 ≤ C) (hs : 0 ≤ s)
    (hinv : ∀ n v, ‖(T.symm : V → V)^[n] v‖ ≤ C * s ^ n * ‖v‖)
    {x : X} (hdef : ∀ n, ‖T (u (f^[n] x)) - u (f (f^[n] x))‖ ≤ D * r ^ n)
    (n : ℕ) :
    dist (jetApprox f T u n x) (jetApprox f T u (n + 1) x) ≤
      C * s * D * (s * r) ^ n := by
  rw [dist_eq_norm, jetApprox_sub_succ]
  refine (hinv _ _).trans ((mul_le_mul_of_nonneg_left (hdef n)
    (mul_nonneg hC (pow_nonneg hs (n + 1)))).trans_eq ?_)
  rw [pow_succ, mul_pow]
  ring

/-- Existence of the limit under a spectral gap. The Taylor constant is
allowed to depend on the starting point. -/
theorem exists_jet_limit [CompleteSpace V] (f : X → X) (T : V ≃L[ℝ] V) (u : X → V)
    (hC : 0 ≤ C) (hs : 0 ≤ s) (hgap : s * r < 1)
    (hinv : ∀ n v, ‖(T.symm : V → V)^[n] v‖ ≤ C * s ^ n * ‖v‖)
    (hdef : ∀ x, ∃ D : ℝ, ∀ n,
      ‖T (u (f^[n] x)) - u (f (f^[n] x))‖ ≤ D * r ^ n) :
    ∃ J : X → V, IsJetLimit f T u J := by
  have h (x : X) : ∃ a, Tendsto (fun n => jetApprox f T u n x) atTop (𝓝 a) := by
    obtain ⟨D, hD⟩ := hdef x
    apply cauchySeq_tendsto_of_complete
    exact cauchySeq_of_le_geometric (s * r) (C * s * D) hgap
      (jetApprox_dist_succ_le hC hs hinv hD)
  exact ⟨fun x => Classical.choose (h x), fun x => Classical.choose_spec (h x)⟩

/-- The distance from any finite approximation to the limit. -/
theorem IsJetLimit.dist_le (hJ : IsJetLimit f T u J)
    (hC : 0 ≤ C) (hs : 0 ≤ s) (hgap : s * r < 1)
    (hinv : ∀ n v, ‖(T.symm : V → V)^[n] v‖ ≤ C * s ^ n * ‖v‖)
    {x : X} (hdef : ∀ n, ‖T (u (f^[n] x)) - u (f (f^[n] x))‖ ≤ D * r ^ n)
    (n : ℕ) :
    dist (jetApprox f T u n x) (J x) ≤ C * s * D * (s * r) ^ n / (1 - s * r) :=
  dist_le_of_le_geometric_of_tendsto (s * r) (C * s * D) hgap
    (jetApprox_dist_succ_le hC hs hinv hdef) (hJ x) n

/-- Every such limit intertwines the return and its linear action. -/
theorem IsJetLimit.semiconj (hJ : IsJetLimit f T u J) : Semiconj J f T := by
  intro x
  have hs : Tendsto (fun n => jetApprox f T u (n + 1) x) atTop (𝓝 (J x)) :=
    (hJ x).comp (tendsto_add_atTop_nat 1)
  have hT : Tendsto (fun n => T (jetApprox f T u (n + 1) x)) atTop (𝓝 (T (J x))) :=
    (T.continuous.tendsto _).comp hs
  have ht : Tendsto (fun n => jetApprox f T u n (f x)) atTop (𝓝 (T (J x))) :=
    hT.congr' (Eventually.of_forall fun n => jetApprox_shift f T u n x)
  exact tendsto_nhds_unique (hJ (f x)) ht

/-- Local injectivity on a set eventually entered by every orbit gives
global injectivity for an injective return. -/
theorem IsJetLimit.injective (hJ : IsJetLimit f T u J) (hf : Injective f) {S : Set X}
    (hlocal : Set.InjOn J S) (henter : ∀ x, ∀ᶠ n : ℕ in atTop, f^[n] x ∈ S) :
    Injective J := by
  intro x y hxy
  obtain ⟨n, hx, hy⟩ := ((henter x).and (henter y)).exists
  apply hf.iterate n
  apply hlocal hx hy
  rw [hJ.semiconj.iterate_right n x, hJ.semiconj.iterate_right n y, hxy]

variable {Y W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {g : Y → Y} {A : W ≃L[ℝ] W} {v K : Y → W}

/-- Compatibility between two jet limits. A change of charts intertwines
the returns, and the linear part in the jet representation intertwines
their linear actions. A decaying remainder along orbits suffices. -/
theorem IsJetLimit.intertwines (hJ : IsJetLimit f T u J) (hK : IsJetLimit g A v K)
    (k : X → Y) (L : V →L[ℝ] W) (hk : Semiconj k f g) (hL : Semiconj L T A)
    (hC : 0 ≤ C) (hs : 0 ≤ s) (hr : 0 ≤ r) (hgap : s * r < 1)
    (hinv : ∀ n w, ‖(A.symm : W → W)^[n] w‖ ≤ C * s ^ n * ‖w‖)
    (hdef : ∀ x, ∃ D : ℝ, ∀ n, ‖v (k (f^[n] x)) - L (u (f^[n] x))‖ ≤ D * r ^ n)
    (x : X) : K (k x) = L (J x) := by
  have hi : Semiconj L T.symm A.symm := by
    intro z
    apply A.injective
    rw [← hL (T.symm z), T.apply_symm_apply, A.apply_symm_apply]
  obtain ⟨D, hD⟩ := hdef x
  have hb (n : ℕ) :
      ‖jetApprox g A v n (k x) - L (jetApprox f T u n x)‖ ≤ C * D * (s * r) ^ n := by
    have he : jetApprox g A v n (k x) - L (jetApprox f T u n x) =
        (A.symm : W → W)^[n] (v (k (f^[n] x)) - L (u (f^[n] x))) := by
      unfold jetApprox
      rw [jet_iterate_sub, hk.iterate_right n x, hi.iterate_right n (u (f^[n] x))]
    rw [he]
    refine (hinv _ _).trans ((mul_le_mul_of_nonneg_left (hD n)
      (mul_nonneg hC (pow_nonneg hs n))).trans_eq ?_)
    rw [mul_pow]
    ring
  have hzero : Tendsto (fun n ↦ jetApprox g A v n (k x) - L (jetApprox f T u n x))
      atTop (𝓝 0) := by
    apply squeeze_zero_norm hb
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg hs hr) hgap).const_mul (C * D)
  have hLJ : Tendsto (fun n => L (jetApprox f T u n x)) atTop (𝓝 (L (J x))) :=
    (L.continuous.tendsto _).comp (hJ x)
  exact sub_eq_zero.mp (tendsto_nhds_unique ((hK (k x)).sub hLJ) hzero)

end SmoothDynamics.RankOne
