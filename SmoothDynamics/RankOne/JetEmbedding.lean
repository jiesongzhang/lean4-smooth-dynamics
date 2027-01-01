/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.JetRegularity
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.FDeriv.Congr

/-!
# The derivative and local inverse of the periodic jet

The first-order intertwining identity makes the derivatives of all
approximants equal at the fixed point. Uniform summability of the derivatives
of the increments transfers that identity to the limit. Applying the inverse
function theorem after extracting the linear coordinates gives a smooth
left inverse defined on an ambient neighborhood, even for positive codimension.
-/

@[expose] public section

open Filter Function
open scoped Topology ContDiff

namespace SmoothDynamics.RankOne

universe uE

variable {E V : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {f : E → E} {T : V ≃L[ℝ] V} {u J : E → V}
  {F : E →L[ℝ] E} {U : E →L[ℝ] V} {L : V →L[ℝ] E}

omit [NormedSpace ℝ E] in
/-- The limit in centered coordinates is itself centered. -/
theorem IsJetLimit.map_zero (hJ : IsJetLimit f T u J) (hf : f 0 = 0) (hu : u 0 = 0) :
    J 0 = 0 := by
  have h (n : ℕ) : jetApprox f T u n 0 = 0 := by
    rw [jetApprox, iterate_fixed hf n, hu, iterate_fixed (_root_.map_zero T.symm)]
  exact tendsto_nhds_unique (hJ 0) (tendsto_const_nhds.congr' (Eventually.of_forall
    fun n => (h n).symm))

/-- Intertwining of the linear terms makes the first derivative independent
of the number of returns. -/
theorem jetApprox_hasFDerivAt (hfix : f 0 = 0) (hf : HasFDerivAt f F 0)
    (hu : HasFDerivAt u U 0) (hlin : Semiconj U F T) (n : ℕ) :
    HasFDerivAt (jetApprox f T u n) U 0 := by
  induction n with
  | zero => exact hu
  | succ n ih =>
    have ih' : HasFDerivAt (jetApprox f T u n) U (f 0) := by rw [hfix]; exact ih
    have he : jetApprox f T u (n + 1) = T.symm.toContinuousLinearMap ∘
        (jetApprox f T u n ∘ f) := by
      funext x
      change jetApprox f T u (n + 1) x = T.symm (jetApprox f T u n (f x))
      rw [← jetApprox_shift f T u n x, T.symm_apply_apply]
    rw [he]
    refine (T.symm.toContinuousLinearMap.hasFDerivAt.comp 0 (ih'.comp 0 hf)).congr_fderiv ?_
    ext v
    change T.symm (U (F v)) = U v
    rw [hlin v, T.symm_apply_apply]

/-- A first derivative estimate alone suffices once the pointwise limit is
known. We differentiate the telescoping sums of consecutive differences. -/
theorem IsJetLimit.hasFDerivAt_of_summable [CompleteSpace V] (hJ : IsJetLimit f T u J)
    (hfix : f 0 = 0) (hf : HasFDerivAt f F 0) (hu : HasFDerivAt u U 0)
    (hlin : Semiconj U F T) {S : Set E} (hS : IsOpen S) (h0 : (0 : E) ∈ S)
    (hg : ∀ n, DifferentiableOn ℝ (jetIncrement f T u n) S)
    {b : ℕ → ℝ} (hb : Summable b)
    (hder : ∀ n x, x ∈ S → ‖fderiv ℝ (jetIncrement f T u n) x‖ ≤ b n) :
    HasFDerivAt J U 0 := by
  have hA := jetApprox_hasFDerivAt hfix hf hu hlin
  have hz (n : ℕ) : fderiv ℝ (jetIncrement f T u n) 0 = 0 := by
    have h := (hA n).sub (hA (n + 1))
    rw [sub_self] at h
    exact h.fderiv
  have hd := tendstoUniformlyOn_tsum_nat
    (f := fun n => fderiv ℝ (jetIncrement f T u n)) hb hder
  have hp : HasFDerivAt (u - J) (∑' n, fderiv ℝ (jetIncrement f T u n) 0) 0 := by
    refine hasFDerivAt_of_tendstoUniformlyOn
      (f := fun N x => ∑ n ∈ Finset.range N, jetIncrement f T u n x) hS hd ?_ ?_ h0
    · intro N y hy
      exact HasFDerivAt.fun_sum fun n _ =>
        ((hg n y hy).differentiableAt (hS.mem_nhds hy)).hasFDerivAt
    · intro x _
      have ht : Tendsto (fun n => u x - jetApprox f T u n x) atTop (𝓝 (u x - J x)) :=
        tendsto_const_nhds.sub (hJ x)
      refine ht.congr' (Eventually.of_forall fun n => ?_)
      exact (Finset.sum_range_sub' (fun j => jetApprox f T u j x) n).symm
  simp only [hz, tsum_zero] at hp
  simpa only [sub_sub_cancel, sub_zero] using hu.sub hp

/-- The ambient left inverse is the inverse of the square map `L ∘ J`,
precomposed with `L`. Its derivative at `J z` is exactly `L`. -/
theorem exists_local_leftInverse [CompleteSpace E] {z : E} {m : ℕ∞ω} (hm : m ≠ 0)
    (hJ : ContDiffAt ℝ m J z) (hd : HasFDerivAt J U z) (hL : LeftInverse L U) :
    ∃ K : V → E, ContDiffAt ℝ m K (J z) ∧ HasFDerivAt K L (J z) ∧
      ∀ᶠ x in 𝓝 z, K (J x) = x := by
  have hg : ContDiffAt ℝ m (L ∘ J) z := L.contDiff.contDiffAt.comp z hJ
  have hg' : HasFDerivAt (L ∘ J) (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) z := by
    refine (L.hasFDerivAt.comp z hd).congr_fderiv ?_
    ext v
    exact hL v
  have hs := hg.hasStrictFDerivAt hg' hm
  refine ⟨hg.localInverse hg' hm ∘ L, (hg.to_localInverse hg' hm).comp (J z)
    L.contDiff.contDiffAt, ?_, hs.eventually_left_inverse⟩
  exact hs.to_localInverse.hasFDerivAt.comp (J z) L.hasFDerivAt

omit [NormedSpace ℝ E] in
/-- The local inverse suffices for injectivity on the entire contracting leaf. -/
theorem IsJetLimit.injective_of_local_leftInverse (hJ : IsJetLimit f T u J)
    (hf : Injective f) (hconv : ∀ x, Tendsto (fun n => f^[n] x) atTop (𝓝 0))
    {K : V → E} (hK : ∀ᶠ x in 𝓝 (0 : E), K (J x) = x) :
    Injective J := by
  refine hJ.injective hf (S := {x | K (J x) = x}) ?_ (fun x => (hconv x).eventually hK)
  intro x hx y hy hxy
  exact Eq.trans (Eq.symm hx) ((congrArg K hxy).trans hy)

variable [CompleteSpace E] [CompleteSpace V] {S : Set E}

/-- Smoothness, the derivative identity, and the ambient inverse germ from
the same geometric estimates as in the smooth convergence theorem. -/
theorem IsJetLimit.localInverse (hJ : IsJetLimit f T u J) (hS : IsOpen S) (h0 : (0 : E) ∈ S)
    (hf : ContDiffOn ℝ ∞ f S) (hmap : Set.MapsTo f S S) (hu : ContDiffOn ℝ ∞ u S)
    (hfix : f 0 = 0) (hf' : HasFDerivAt f F 0) (hu' : HasFDerivAt u U 0)
    (hlin : Semiconj U F T) (hL : LeftInverse L U)
    {C s r : ℝ} {D : ℕ → ℝ} (hC : 0 ≤ C) (hs : 0 ≤ s) (hr : 0 ≤ r) (hgap : s * r < 1)
    (hinv : ∀ n v, ‖(T.symm : V → V)^[n] v‖ ≤ C * s ^ n * ‖v‖)
    (hdef : ∀ k n x, x ∈ S →
      ‖iteratedFDeriv ℝ k (jetTaylorError f T u n) x‖ ≤ D k * r ^ n) :
    ContDiffAt ℝ ∞ J 0 ∧ HasFDerivAt J U 0 ∧
      ∃ K : V → E, ContDiffAt ℝ ∞ K (J 0) ∧ HasFDerivAt K L (J 0) ∧
        ∀ᶠ x in 𝓝 (0 : E), K (J x) = x := by
  have hsm := (hJ.contDiffOn hS hf hmap hu hC hs hr hgap hinv hdef).contDiffAt (hS.mem_nhds h0)
  have hA := jetApprox_contDiffOn T hf hmap hu
  have hb := ((hasSum_geometric_of_lt_one (mul_nonneg hs hr) hgap).mul_left
    (C * s * D 1)).summable
  have hd : HasFDerivAt J U 0 := by
    refine hJ.hasFDerivAt_of_summable hfix hf' hu' hlin hS h0 ?_ hb ?_
    · intro n
      exact ((hA n).sub (hA (n + 1))).differentiableOn (by simp)
    · intro n x hx
      simpa only [norm_iteratedFDeriv_one] using
        jetIncrement_derivative_le hC hs hinv (hdef 1 n x hx)
  exact ⟨hsm, hd, exists_local_leftInverse (by simp) hsm hd hL⟩

end SmoothDynamics.RankOne
