/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.JetEmbedding
public import SmoothDynamics.RankOne.JetProper

/-!
# Extending the periodic jet from an attracting chart

A finite initial segment of an orbit does not affect convergence of the
renormalized approximants. The conjugacy equation then propagates regularity
and injectivity of the derivative backwards along the orbit. We assemble the
embedding conclusion from local Taylor estimates and linear growth bounds.
The choice of the jet representation and the spectral subspace remains an
input to these statements.
-/

@[expose] public section

open Filter Function Topology
open scoped ContDiff

namespace SmoothDynamics.RankOne

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The Taylor estimate is only needed after entry into the chart. -/
theorem exists_jet_limit_of_entrance [CompleteSpace V] {X : Type*}
    (f : X → X) (T : V ≃L[ℝ] V) (u : X → V) {S : Set X}
    (henter : ∀ x, ∃ n : ℕ, f^[n] x ∈ S)
    {C s r D : ℝ} (hC : 0 ≤ C) (hs : 0 ≤ s) (hgap : s * r < 1)
    (hinv : ∀ n v, ‖(T.symm : V → V)^[n] v‖ ≤ C * s ^ n * ‖v‖)
    (hdef : ∀ x ∈ S, ∀ n, ‖T (u (f^[n] x)) - u (f (f^[n] x))‖ ≤ D * r ^ n) :
    ∃ J : X → V, IsJetLimit f T u J := by
  have h (x : X) : ∃ a, Tendsto (fun n => jetApprox f T u n x) atTop (𝓝 a) := by
    obtain ⟨N, hN⟩ := henter x
    obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete
      (cauchySeq_of_le_geometric (f := fun n => jetApprox f T u n (f^[N] x))
        (s * r) (C * s * D) hgap
        (jetApprox_dist_succ_le hC hs hinv (hdef _ hN)))
    refine ⟨(T.symm : V → V)^[N] a, (tendsto_add_atTop_iff_nat N).mp ?_⟩
    refine (((T.symm.continuous.iterate N).tendsto a).comp ha).congr'
      (Eventually.of_forall fun n => ?_)
    change (T.symm : V → V)^[N] (jetApprox f T u n (f^[N] x)) = jetApprox f T u (n + N) x
    unfold jetApprox
    rw [iterate_add_apply f, Nat.add_comm n N, iterate_add_apply]
  exact ⟨fun x => Classical.choose (h x), fun x => Classical.choose_spec (h x)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E → E} {T : V ≃L[ℝ] V} {u J : E → V}

/-- A semiconjugacy with a linear automorphism is smooth wherever a smooth
iterate takes values in the smooth part of the semiconjugacy. -/
theorem IsJetLimit.global_contDiff (hJ : IsJetLimit f T u J) {m : ℕ∞ω}
    (hf : ContDiff ℝ m f) {S : Set E} (hS : IsOpen S)
    (henter : ∀ x, ∃ n : ℕ, f^[n] x ∈ S) (hlocal : ContDiffOn ℝ m J S) :
    ContDiff ℝ m J := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  obtain ⟨n, hn⟩ := henter x
  induction n generalizing x with
  | zero => exact hlocal.contDiffAt (hS.mem_nhds hn)
  | succ n ih =>
    rw [iterate_succ_apply] at hn
    have h := T.symm.contDiff.contDiffAt.comp x ((ih (f x) hn).comp x hf.contDiffAt)
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    change J z = T.symm (J (f z))
    rw [hJ.semiconj z, T.symm_apply_apply]

/-- Differentiate a germ of a left inverse to prove injectivity of the
derivative. No finite-dimensionality assumption is needed. -/
theorem injective_fderiv_of_local_leftInverse {K : V → E} {x : E}
    (hj : DifferentiableAt ℝ J x) (hk : DifferentiableAt ℝ K (J x))
    (hleft : ∀ᶠ y in 𝓝 x, K (J y) = y) : Injective (fderiv ℝ J x) := by
  have he : K ∘ J =ᶠ[𝓝 x] id := hleft
  have hd : (fderiv ℝ K (J x)).comp (fderiv ℝ J x) = ContinuousLinearMap.id ℝ E :=
    (hk.hasFDerivAt.comp x hj.hasFDerivAt).unique
      ((hasFDerivAt_id x).congr_of_eventuallyEq he)
  have hi : LeftInverse (fderiv ℝ K (J x)) (fderiv ℝ J x) :=
    fun v => DFunLike.congr_fun hd v
  exact hi.injective

/-- Transport injectivity of the derivative backwards from the center.
Differentiating the intertwining equation needs only one derivative. -/
theorem IsJetLimit.immersion (hJ : IsJetLimit f T u J)
    (hf : Differentiable ℝ f) (hi : ∀ x, Injective (fderiv ℝ f x))
    (hj : Differentiable ℝ J) (hconv : ∀ x, Tendsto (fun n => f^[n] x) atTop (𝓝 0))
    {K : V → E} (hk : ContDiffAt ℝ 1 K (J 0))
    (hleft : ∀ᶠ y in 𝓝 (0 : E), K (J y) = y) (x : E) :
    Injective (fderiv ℝ J x) := by
  have hnear : ∀ᶠ y in 𝓝 (0 : E), Injective (fderiv ℝ J y) := by
    have he : K ∘ J =ᶠ[𝓝 (0 : E)] id := hleft
    have hd := (hj 0).continuousAt.tendsto.eventually (hk.eventually (by simp))
    filter_upwards [hd, he.eventuallyEq_nhds] with y hy hey
    exact injective_fderiv_of_local_leftInverse (hj y) hy.differentiableAt_one hey
  obtain ⟨n, hn⟩ := ((hconv x).eventually hnear).exists
  change Injective (fderiv ℝ J (f^[n] x)) at hn
  induction n generalizing x with
  | zero => exact hn
  | succ n ih =>
    rw [iterate_succ_apply] at hn
    have he : J ∘ f = (T : V → V) ∘ J := funext hJ.semiconj
    have hd := (hj (f x)).hasFDerivAt.comp x (hf x).hasFDerivAt
    rw [he] at hd
    have heq := hd.unique (T.toContinuousLinearMap.hasFDerivAt.comp x (hj x).hasFDerivAt)
    intro v w hvw
    apply hi x
    apply ih (f x) hn
    change ((fderiv ℝ J (f x)).comp (fderiv ℝ f x)) v =
      ((fderiv ℝ J (f x)).comp (fderiv ℝ f x)) w
    rw [heq]
    exact congrArg T hvw

universe uE

/-- The embedding part of Lemma 2.2 in global leaf coordinates. The
untransported Taylor estimates hold only on a forward invariant open chart.
Neither an extension of the limit nor a global estimate is assumed. -/
theorem exists_jet_embedding {E V : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [WeaklyLocallyCompactSpace E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (f : E ≃ₜ E) (T : V ≃L[ℝ] V) (u : E → V) {S : Set E}
    (hS : IsOpen S) (h0 : (0 : E) ∈ S) (hmap : Set.MapsTo f S S)
    (hf : ContDiff ℝ ∞ f) (hfi : Differentiable ℝ f.symm)
    (hconv : ∀ x, Tendsto (fun n => f^[n] x) atTop (𝓝 0))
    (hu : ContDiffOn ℝ ∞ u S) (hfix : f 0 = 0) (hu0 : u 0 = 0)
    {F : E →L[ℝ] E} {U : E →L[ℝ] V} {L : V →L[ℝ] E}
    (hf' : HasFDerivAt f F 0) (hu' : HasFDerivAt u U 0)
    (hlin : Semiconj U F T) (hL : LeftInverse L U)
    (hT : Tendsto (fun n : ℕ => ‖(T ^ n).toContinuousLinearMap‖) atTop (𝓝 0))
    {C s r : ℝ} {D : ℕ → ℝ} (hC : 0 ≤ C) (hs : 0 ≤ s) (hr : 0 ≤ r) (hgap : s * r < 1)
    (hinv : ∀ n v, ‖(T.symm : V → V)^[n] v‖ ≤ C * s ^ n * ‖v‖)
    (hdef : ∀ k n x, x ∈ S →
      ‖iteratedFDeriv ℝ k (jetTaylorError f T u n) x‖ ≤ D k * r ^ n) :
    ∃ J : E → V, IsJetLimit f T u J ∧ J 0 = 0 ∧ Semiconj J f T ∧
      ContDiff ℝ ∞ J ∧ HasFDerivAt J U 0 ∧
      (∀ x, Injective (fderiv ℝ J x)) ∧ IsClosedEmbedding J ∧
      ∃ K : V → E, ContDiffAt ℝ ∞ K (J 0) ∧ HasFDerivAt K L (J 0) ∧
        ∀ᶠ x in 𝓝 (0 : E), K (J x) = x := by
  have henter (x : E) : ∃ n : ℕ, f^[n] x ∈ S := by
    have h : ∀ᶠ n : ℕ in atTop, f^[n] x ∈ S := (hconv x).eventually (hS.mem_nhds h0)
    exact h.exists
  have hval (x : E) (hx : x ∈ S) (n : ℕ) :
      ‖T (u (f^[n] x)) - u (f (f^[n] x))‖ ≤ D 0 * r ^ n := by
    simpa only [norm_iteratedFDeriv_zero, jetTaylorError] using hdef 0 n x hx
  obtain ⟨J, hJ⟩ := exists_jet_limit_of_entrance f T u henter hC hs hgap hinv hval
  have hz := hJ.map_zero hfix hu0
  have hsm := hJ.global_contDiff hf hS henter
    (hJ.contDiffOn hS hf.contDiffOn hmap hu hC hs hr hgap hinv hdef)
  obtain ⟨_, hd, K, hk, hk', hl⟩ := hJ.localInverse hS h0 hf.contDiffOn hmap hu
    hfix hf' hu' hlin hL hC hs hr hgap hinv hdef
  have hi := hJ.injective_of_local_leftInverse f.injective hconv hl
  have hc := hJ.isClosedEmbedding hsm.continuous hi hfix hz hconv hT
  refine ⟨J, hJ, hz, hJ.semiconj, hsm, hd, ?_, hc, K, hk, hk', hl⟩
  have hfd := hf.differentiable (by simp)
  have hfi' (x : E) : Injective (fderiv ℝ f x) :=
    injective_fderiv_of_local_leftInverse (hfd x) (hfi (f x))
      (Eventually.of_forall f.symm_apply_apply)
  exact hJ.immersion hfd hfi' (hsm.differentiable (by simp)) hconv (hk.of_le (by simp)) hl

end SmoothDynamics.RankOne
