/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.JetEvaluation
public import SmoothDynamics.RankOne.Return

/-!
# The Taylor identities after the spectral projection

The full column comes from scalar functions. Given a spectral splitting of
its return, we derive the compatibility conditions in ReturnJet. The strict
inequality on the inverse tangent map guarantees that the projection
does not lose a tangent direction.
-/

@[expose] public section

open Function Filter Topology
open scoped ContDiff

namespace SmoothDynamics.RankOne

universe u

variable {V R B E : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup R] [NormedSpace ℝ R] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {T : V ≃L[ℝ] V} {A : R ≃L[ℝ] R}
    {F : B ≃L[ℝ] B} {d : ℕ} {r c : ℝ}

/-- Taking a linear image preserves vanishing to each fixed order. -/
theorem flat_postcompose (p : V →L[ℝ] R) {g : E → V}
    (hg : ContDiff ℝ ∞ g) {j : ℕ} (hj : iteratedFDeriv ℝ j g 0 = 0) :
    iteratedFDeriv ℝ j (p ∘ g) 0 = 0 := by
  rw [p.iteratedFDeriv_comp_left (i := j) hg.contDiffAt (by simp), hj]
  apply ContinuousMultilinearMap.ext
  intro m
  exact map_zero p

/-- Restrict an endomorphism of the full column that commutes with
the return. The hypotheses on the smooth map involve just a finite jet. -/
theorem SpectralSplit.flat_intertwiner (X : SpectralSplit T A F r)
    {S : V ≃L[ℝ] V} (hS : Semiconj S T T) {u : E → V} {k : E → E}
    (hu : ContDiff ℝ ∞ u) (hk : ContDiff ℝ ∞ k)
    (h : ∀ j < d, iteratedFDeriv ℝ j (u ∘ k - S ∘ u) 0 = 0) (j : ℕ) (hj : j < d) :
    iteratedFDeriv ℝ j
      ((X.p ∘ u) ∘ k - (X.restrictEquiv X S hS) ∘ (X.p ∘ u)) 0 = 0 := by
  have he : (X.p ∘ u) ∘ k - (X.restrictEquiv X S hS) ∘ (X.p ∘ u) =
      X.p ∘ (u ∘ k - S ∘ u) := by
    funext x
    change X.p (u (k x)) - X.induced X S.toContinuousLinearMap (X.p (u x)) =
      X.p (u (k x) - S (u x))
    rw [X.induced_projection X (L := S.toContinuousLinearMap) hS (u x)]
    exact (map_sub X.p (u (k x)) (S (u x))).symm
  rw [he]
  exact flat_postcompose X.p ((hu.comp hk).sub (S.contDiff.comp hu)) (h j hj)

/-- The error for the return uses the opposite sign, chosen for
telescoping along forward iterates. -/
theorem SpectralSplit.flat_return (X : SpectralSplit T A F r)
    {u : E → V} {f : E → E} (hu : ContDiff ℝ ∞ u) (hf : ContDiff ℝ ∞ f)
    (h : ∀ j < d, iteratedFDeriv ℝ j (u ∘ f - T ∘ u) 0 = 0) (j : ℕ) (hj : j < d) :
    iteratedFDeriv ℝ j (jetTaylorError f A (X.p ∘ u) 0) 0 = 0 := by
  have he : jetTaylorError f A (X.p ∘ u) 0 = -(X.p ∘ (u ∘ f - T ∘ u)) := by
    funext x
    change A (X.p (u x)) - X.p (u (f x)) = -X.p (u (f x) - T (u x))
    rw [map_sub, X.projection (u x), neg_sub]
  rw [he, iteratedFDeriv_neg_apply, neg_eq_zero]
  exact flat_postcompose X.p ((hu.comp hf).sub (T.contDiff.comp hu)) (h j hj)

/-- The first derivative still has a left inverse after cutting off
the fast part of the full jet. -/
theorem SpectralSplit.split_derivative (X : SpectralSplit T A F r)
    {u : E → V} {G : E ≃L[ℝ] E} (hu : ContDiff ℝ ∞ u)
    (hs : ∃ L : V →L[ℝ] E, LeftInverse L (fderiv ℝ u 0))
    (h : Semiconj (fderiv ℝ u 0) G T)
    (hg : gelfandRadius G.symm.toContinuousLinearMap * r < 1) :
    ∃ L : R →L[ℝ] E, LeftInverse L (fderiv ℝ (X.p ∘ u) 0) := by
  obtain ⟨L, hl⟩ := hs
  have hd : fderiv ℝ (X.p ∘ u) 0 = X.p.comp (fderiv ℝ u 0) :=
    (X.p.hasFDerivAt.comp 0 (hu.differentiable (by simp) 0).hasFDerivAt).fderiv
  refine ⟨L.comp X.i, fun x ↦ ?_⟩
  rw [hd]
  exact (congrArg L (X.fixes_tangent (U := fderiv ℝ u 0) (G := G) h hg x)).trans (hl x)

/-- Package the projected germ as a return jet. The splitting and
radius estimates concern only linear maps on finite Taylor data. -/
theorem SpectralSplit.returnJet (X : SpectralSplit T A F (c ^ d))
    {f : E ≃ₜ E} {u : E → V} {G : E ≃L[ℝ] E}
    (hf : ContDiff ℝ ∞ f) (hi : Differentiable ℝ f.symm)
    (h0 : f 0 = 0) (ha : ∀ x, Tendsto (fun n ↦ f^[n] x) atTop (𝓝 0))
    (hu : ContDiff ℝ ∞ u) (hu0 : u 0 = 0)
    (hs : ∃ L : V →L[ℝ] E, LeftInverse L (fderiv ℝ u 0))
    (hd : 1 < d) (h : ∀ j < d, iteratedFDeriv ℝ j (u ∘ f - T ∘ u) 0 = 0)
    (hg : HasFDerivAt f G.toContinuousLinearMap 0)
    (hsmall : ‖fderiv ℝ f 0‖ < c) (hc : c ≤ 1)
    (hgap : gelfandRadius G.symm.toContinuousLinearMap * c ^ d < 1)
    (hcon : gelfandRadius A.toContinuousLinearMap < 1) : ReturnJet f A (X.p ∘ u) d c := by
  have he : jetTaylorError f T u 0 = -(u ∘ f - T ∘ u) := by
    funext x
    exact (neg_sub (u (f x)) (T (u x))).symm
  have h₁ : iteratedFDeriv ℝ 1 (jetTaylorError f T u 0) 0 = 0 := by
    rw [he, iteratedFDeriv_neg_apply, h 1 hd, neg_zero]
  have ht : Semiconj (fderiv ℝ u 0) G T :=
    linear_intertwining_of_jet (T := T) (F := G.toContinuousLinearMap)
      h0 hg (hu.differentiable (by simp) 0).hasFDerivAt h₁
  exact ⟨hf, hi, h0, ha, Eventually.of_forall (fun _ ↦ (X.p.contDiff.comp hu).contDiffAt),
    by rw [comp_apply, hu0, map_zero], X.split_derivative (G := G) hu hs ht hgap, hd,
    X.flat_return hu hf h, hsmall, hc, hcon, X.slow⟩

namespace ScalarJet

variable [FiniteDimensional ℝ E]

/-- Construct the Taylor data from the return itself. There is no
independent choice of polynomial coefficients, coordinate span or
embedding. What remains to be supplied is the spectral splitting of
the linear action and the two contraction estimates. -/
theorem projected_return {f : E ≃ₜ E} {G : E ≃L[ℝ] E}
    (hf : ContDiff ℝ ∞ f) (hi : ContDiff ℝ ∞ f.symm)
    (h0 : f 0 = 0) (ha : ∀ x, Tendsto (fun n ↦ f^[n] x) atTop (𝓝 0))
    (hd : 1 < d) (hg : HasFDerivAt f G.toContinuousLinearMap 0)
    (hsmall : ‖fderiv ℝ f 0‖ < c) (hc : c ≤ 1)
    (hgap : gelfandRadius G.symm.toContinuousLinearMap * c ^ d < 1)
    (X : SpectralSplit (representation d f hf hi h0) A F (c ^ d))
    (hcon : gelfandRadius A.toContinuousLinearMap < 1) :
    ReturnJet f A (X.p ∘ column E d) d c :=
  X.returnJet (G := G) hf (hi.differentiable (by simp)) h0 ha
    (column_smooth E d) (column_zero E d) (column_leftInverse d hd) hd
    (fun _ hj ↦ column_flat d hf h0 hj) hg hsmall hc hgap hcon

/-- A commuting change of coordinates induces a compatible linear
isomorphism on the retained space. The flatness that enters the
covariance argument is a consequence. -/
theorem projected_change {f k : E ≃ₜ E} (hf : ContDiff ℝ ∞ f) (hi : ContDiff ℝ ∞ f.symm)
    (h0 : f 0 = 0) (hk : ContDiff ℝ ∞ k) (hk' : ContDiff ℝ ∞ k.symm)
    (hk0 : k 0 = 0) (he : Semiconj k f f)
    (X : SpectralSplit (representation d f hf hi h0) A F r) :
    ∃ S : R ≃L[ℝ] R, Semiconj S A A ∧
      ContDiff ℝ ∞ ((X.p ∘ column E d) ∘ k - S ∘ (X.p ∘ column E d)) ∧
      ∀ j < d, iteratedFDeriv ℝ j
        ((X.p ∘ column E d) ∘ k - S ∘ (X.p ∘ column E d)) 0 = 0 := by
  let L := representation d k hk hk' hk0
  have hL : Semiconj L (representation d f hf hi h0) (representation d f hf hi h0) :=
    matrix_commute d hk hk0 hf h0 he
  let S := X.restrictEquiv X L hL
  have hu := X.p.contDiff.comp (column_smooth E d)
  exact ⟨S, X.induced_semiconj X (L := L.toContinuousLinearMap) hL,
    (hu.comp hk).sub (S.contDiff.comp hu),
    X.flat_intertwiner (S := L) hL (column_smooth E d) hk
      (fun _ hj ↦ column_flat d hk hk0 hj)⟩

end ScalarJet

end SmoothDynamics.RankOne
