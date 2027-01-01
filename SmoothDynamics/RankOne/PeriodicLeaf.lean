/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.JetComplex
public import SmoothDynamics.RankOne.JetRadius
public import SmoothDynamics.RankOne.CutSplit

/-!
# The linear model on one contracting leaf

The hypotheses on the return are expressed in global Euclidean leaf
coordinates with a contracting derivative at the origin. There is no
assumed jet representation, splitting or approximate linearization.
The same embedding serves every smooth element fixing the center and
commuting with the return.
-/

@[expose] public section

open Function Filter Topology
open scoped ContDiff

namespace SmoothDynamics.RankOne

universe u

/-- Choose one finite order from a derivative contraction estimate and
a bound on the inverse tangent map. -/
theorem exists_cut_order (D : ℝ) {c : ℝ} (hc : 0 < c) (hc' : c < 1) :
    ∃ d : ℕ, 1 < d ∧ D * c ^ d < 1 := by
  have h : Tendsto (fun n : ℕ ↦ D * c ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hc.le hc').const_mul D
  exact ((eventually_gt_atTop (1 : ℕ)).and (h.eventually (gt_mem_nhds zero_lt_one))).exists

namespace ScalarJet

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {d : ℕ} {c : ℝ} {f : E ≃ₜ E}

/-- The real restriction of the complex column action still pairs with scalar jets. -/
theorem complex_power_pairing (hf : ContDiff ℝ ∞ f) (hi : ContDiff ℝ ∞ f.symm)
    (h0 : f 0 = 0) (n : ℕ) (v : ComplexColumn E d) (q : Space E d) :
    (((complexRepresentation d f hf hi h0).restrictScalars ℝ).toContinuousLinearMap ^ n)
      v q = v ((action d hf h0 ^ n) q) := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ (action d hf h0)]
    exact ih (action d hf h0 q)

/-- Duality transfers the power bound for scalar pullback to the complex column. -/
theorem complex_radius_bound (d : ℕ) (hf : ContDiff ℝ ∞ f) (hi : ContDiff ℝ ∞ f.symm)
    (h0 : f 0 = 0) (hfc : ‖fderiv ℝ f 0‖ < c) (hc : c < 1) :
    gelfandRadius ((complexRepresentation d f hf hi h0).restrictScalars ℝ).toContinuousLinearMap
      ≤ c := by
  have hc0 := (norm_nonneg (fderiv ℝ f 0)).trans hfc.le
  obtain ⟨C, hC, h⟩ := action_pow_bound d hf h0 hfc hc
  refine gelfandRadius_le_of_bound (C := C) hc0 (fun n ↦ ?_)
  have hCn := mul_nonneg hC (pow_nonneg hc0 n)
  refine ContinuousLinearMap.opNorm_le_bound _ hCn (fun v ↦ ?_)
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hCn (norm_nonneg v)) (fun q ↦ ?_)
  rw [complex_power_pairing (d := d) (f := f) hf hi h0 n v q]
  exact (v.le_opNorm_of_le (h n q)).trans_eq
    ((mul_left_comm ‖v‖ (C * c ^ n) ‖q‖).trans (mul_assoc _ _ _).symm)

/-- The Taylor identities needed for the wall argument, for every
smooth commuting element at this center, on a common retained space. -/
theorem exists_equivariant_return {G : E ≃L[ℝ] E}
    (hf : ContDiff ℝ ∞ f) (hi : ContDiff ℝ ∞ f.symm) (h0 : f 0 = 0)
    (ha : ∀ x, Tendsto (fun n ↦ f^[n] x) atTop (𝓝 0))
    (hfc : ‖fderiv ℝ f 0‖ < c) (hc : c < 1)
    (hg : HasFDerivAt f G.toContinuousLinearMap 0)
    (hd : 1 < d) (hgap : gelfandRadius G.symm.toContinuousLinearMap * c ^ d < 1) :
    ∃ (U : Submodule ℂ (ComplexColumn E d)) (A : U ≃L[ℝ] U) (u : E → U),
      ReturnJet f A u d c ∧
      ∀ k : E ≃ₜ E, ContDiff ℝ ∞ k → ContDiff ℝ ∞ k.symm → k 0 = 0 → Semiconj k f f →
        ∃ S : U ≃L[ℝ] U, Semiconj S A A ∧ ContDiff ℝ ∞ (u ∘ k - S ∘ u) ∧
          ∀ j < d, iteratedFDeriv ℝ j (u ∘ k - S ∘ u) 0 = 0 := by
  let T := complexRepresentation d f hf hi h0
  have hc0 := (norm_nonneg (fderiv ℝ f 0)).trans_lt hfc
  obtain ⟨U, V, A, F, ⟨X⟩⟩ := exists_spectral_split T (pow_pos hc0 d)
  have hcon := X.radius_le.trans_lt ((complex_radius_bound d hf hi h0 hfc hc).trans_lt hc)
  have hu := complex_column_smooth E d
  refine ⟨U, A, X.p ∘ complexColumn E d, ?_, ?_⟩
  · exact X.returnJet (G := G) hf (hi.differentiable (by simp)) h0 ha hu
      (complex_column_zero E d) (complex_column_leftInverse (E := E) d hd)
      hd (fun _ hj ↦ complex_column_flat d hf h0 hj) hg hfc hc.le hgap hcon
  intro k hk hk' hk0 he
  let L := (complexRepresentation d k hk hk' hk0).restrictScalars ℝ
  have hL : Semiconj L (T.restrictScalars ℝ) (T.restrictScalars ℝ) :=
    complex_matrix_commute d hk hk0 hf h0 he
  let S := X.restrictEquiv X L hL
  have hp : ContDiff ℝ ∞ (X.p ∘ complexColumn E d) := X.p.contDiff.comp hu
  exact ⟨S, X.induced_semiconj X (L := L.toContinuousLinearMap) hL,
    (hp.comp hk).sub (S.contDiff.comp hp),
    X.flat_intertwiner (S := L) hL hu hk
      (fun _ hj ↦ complex_column_flat d hk hk0 hj)⟩

end ScalarJet

open ScalarJet

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

set_option maxHeartbeats 600000 in
-- The order and the retained subspace are both existentially quantified.
/-- One order and one target work for every smooth symmetry fixing
the return. The common center is forced by global attraction. -/
theorem exists_return_data (f : E ≃ₜ E)
    (hf : ContDiff ℝ ∞ f) (hi : ContDiff ℝ ∞ f.symm) (h0 : f 0 = 0)
    (ha : ∀ x, Tendsto (fun n ↦ f^[n] x) atTop (𝓝 0))
    (hc : ‖fderiv ℝ f 0‖ < 1) :
    ∃ (d : ℕ) (c : ℝ) (U : Submodule ℂ (ComplexColumn E d)) (A : U ≃L[ℝ] U) (u : E → U),
      ReturnJet f A u d c ∧
      ∀ k : E ≃ₜ E, ContDiff ℝ ∞ k → ContDiff ℝ ∞ k.symm → Semiconj k f f →
        ∃ S : U ≃L[ℝ] U, Semiconj S A A ∧ ContDiff ℝ ∞ (u ∘ k - S ∘ u) ∧
          ∀ j < d, iteratedFDeriv ℝ j (u ∘ k - S ∘ u) 0 = 0 := by
  obtain ⟨c, hfc, hc'⟩ := exists_between hc
  obtain ⟨G, hg⟩ := exists_tangent_equiv f h0
    (hf.differentiable (by simp) 0) (hi.differentiable (by simp) 0)
  obtain ⟨d, hd, hgap⟩ := exists_cut_order (gelfandRadius G.symm.toContinuousLinearMap)
    ((norm_nonneg (fderiv ℝ f 0)).trans_lt hfc) hc'
  obtain ⟨U, A, u, h, hk⟩ := exists_equivariant_return (f := f) (G := G) (d := d)
    hf hi h0 ha hfc hc' hg hd hgap
  refine ⟨d, c, U, A, u, h, fun k hk₁ hk₂ he ↦ ?_⟩
  have hfix : f (k 0) = k 0 := (he 0).symm.trans (congrArg k h0)
  have hk0 : k 0 = 0 := by
    have hiter (n : ℕ) : f^[n] (k 0) = k 0 := Function.iterate_fixed hfix n
    have ht : Tendsto (fun n ↦ f^[n] (k 0)) atTop (𝓝 (k 0)) := by
      simp only [hiter]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique ht (ha (k 0))
  exact hk k hk₁ hk₂ hk0 he

/-- The spectral radius of the underlying real linear map. -/
noncomputable abbrev returnRadius {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : V ≃L[ℝ] V) : ℝ :=
  gelfandRadius A.toContinuousLinearMap

set_option maxHeartbeats 600000 in
-- Type checking the derivatives on the retained subspace unfolds the complex dual.
/-- A proper smooth embedding in linear coordinates for the whole smooth
centralizer of one contracting return fixing its center.

The leaf has already been put in global Euclidean coordinates, with
the derivative of the chosen return strictly contractive at zero. -/
theorem exists_periodic_leaf_model (f : E ≃ₜ E)
    (hf : ContDiff ℝ ∞ f) (hi : ContDiff ℝ ∞ f.symm) (h0 : f 0 = 0)
    (ha : ∀ x, Tendsto (fun n ↦ f^[n] x) atTop (𝓝 0))
    (hc : ‖fderiv ℝ f 0‖ < 1) :
    ∃ (d : ℕ) (U : Submodule ℂ (ComplexColumn E d)) (A : U ≃L[ℝ] U) (J : E → U),
      @returnRadius U U.normedAddCommGroup U.normedSpace A < 1 ∧
      J 0 = 0 ∧ Semiconj J f A ∧ ContDiff ℝ ∞ J ∧
      (∀ x, Injective (fderiv ℝ J x)) ∧ IsClosedEmbedding J ∧
      (∃ K : U → E, ContDiffAt ℝ ∞ K (J 0) ∧ ∀ᶠ x in 𝓝 (0 : E), K (J x) = x) ∧
      ∀ k : E ≃ₜ E, ContDiff ℝ ∞ k → ContDiff ℝ ∞ k.symm → Semiconj k f f →
        ∃ S : U ≃L[ℝ] U, Semiconj S A A ∧ Semiconj J k S := by
  obtain ⟨d, _, U, A, _, h, hk⟩ := exists_return_data f hf hi h0 ha hc
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  let : CompleteSpace U := FiniteDimensional.completeSpace ℂ U
  obtain ⟨J, hJ, hz, hsemi, hs, _, hm, hb, hl⟩ := h.realize
  refine ⟨d, U, A, J, h.contracting, hz, hsemi, hs, hm, hb, hl, ?_⟩
  intro k hk₁ hk₂ he
  obtain ⟨S, hS, hs', hflat⟩ := hk k hk₁ hk₂ he
  exact ⟨S, hS, h.covariance (L := S.toContinuousLinearMap) hJ he hS
    (Eventually.of_forall fun _ ↦ hs'.contDiffAt) hflat⟩

end SmoothDynamics.RankOne
