import RenormalisationCLT.Pesin.Unstable.LocalHolderCalculus

/-!
# Inverting a local map with Hölder differential

Invertibility at a single point suffices. On a smaller neighborhood the
differential of the inverse is the composition of the local inverse, the
forward differential, and inversion of continuous linear maps.
-/

open Filter Topology
open RenormalisationCLT.PesinUnstable.Charts

namespace SmoothDynamics.Pesin

variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {β : ℝ} {g : U → V}

/-- A local diffeomorphism fixing zero, with locally Hölder derivatives in
both directions. The forward function is specified even outside the source. -/
def LocalDiffeoAtZero (β : ℝ) (g : U → V) : Prop :=
  ∃ e : OpenPartialHomeomorph U V, (e : U → V) = g ∧ (0 : U) ∈ e.source ∧ e 0 = 0 ∧
    ContDiffAt ℝ 1 e 0 ∧ LocHolderAt (fderiv ℝ e) β 0 ∧
    ContDiffAt ℝ 1 e.symm 0 ∧ LocHolderAt (fderiv ℝ e.symm) β 0

/-- A partial homeomorphism with invertible differential at the point of
interest preserves the Hölder exponent of its differential under inversion. -/
theorem holder_fderiv_symm [CompleteSpace U] {e : OpenPartialHomeomorph U V}
    {y : V} {A : U ≃L[ℝ] V} (hβ : 0 ≤ β) (hy : y ∈ e.target)
    (hd : HasFDerivAt e (A : U →L[ℝ] V) (e.symm y))
    (hc : ContDiffAt ℝ 1 e (e.symm y)) (hh : LocHolderAt (fderiv ℝ e) β (e.symm y)) :
    LocHolderAt (fderiv ℝ e.symm) β y := by
  have hi := e.contDiffAt_symm hy hd hc
  have hD : ContinuousAt (fderiv ℝ e ∘ e.symm) y :=
    (hc.continuousAt_fderiv one_ne_zero).comp hi.continuousAt
  have hI : (fderiv ℝ e (e.symm y)).IsInvertible := ⟨A, hd.fderiv.symm⟩
  have hinv : ContDiffAt ℝ 1 ContinuousLinearMap.inverse (fderiv ℝ e (e.symm y)) := by
    rw [hd.fderiv]
    exact contDiffAt_map_inverse A
  obtain ⟨K, s, hs, hK⟩ := hi.exists_lipschitzOnWith
  refine ((hh.comp_lipschitz hβ hi.continuousAt hs hK).lipschitz_comp hD hinv).congr ?_
  filter_upwards [e.open_target.mem_nhds hy, hi.continuousAt.eventually (hc.eventually (by simp)),
    hD.eventually hI.eventually_nhds] with v hv hcv hInv
  obtain ⟨D, he⟩ := hInv
  have hDv : HasFDerivAt e (D : U →L[ℝ] V) (e.symm v) := by
    rw [he]
    exact (hcv.differentiableAt one_ne_zero).hasFDerivAt
  rw [Function.comp_apply, Function.comp_apply, hDv.fderiv, ContinuousLinearMap.inverse_equiv]
  exact (e.hasFDerivAt_symm hv hDv).fderiv.symm

/-- Local inverse theorem with no loss of Hölder exponent. -/
theorem LocalDiffeoAtZero.of_bijective [FiniteDimensional ℝ U] [FiniteDimensional ℝ V]
    (hβ : 0 ≤ β) (h0 : g 0 = 0) (hg : ContDiffAt ℝ 1 g 0)
    (hh : LocHolderAt (fderiv ℝ g) β 0) (hb : Function.Bijective (fderiv ℝ g 0)) :
    LocalDiffeoAtZero β g := by
  let := FiniteDimensional.completeSpace ℝ U
  let A := (LinearEquiv.ofBijective (fderiv ℝ g 0).toLinearMap hb).toContinuousLinearEquiv
  have hd : HasFDerivAt g (A : U →L[ℝ] V) 0 :=
    (hg.differentiableAt one_ne_zero).hasFDerivAt
  let e := hg.toOpenPartialHomeomorph g hd one_ne_zero
  have hs : (0 : U) ∈ e.source := hg.mem_toOpenPartialHomeomorph_source hd one_ne_zero
  have he : e 0 = 0 := h0
  have ht : (0 : V) ∈ e.target := he ▸ e.map_source hs
  have hz : e.symm 0 = 0 := by rw [← he, e.left_inv hs]
  have hde : HasFDerivAt e (A : U →L[ℝ] V) (e.symm 0) := hz.symm ▸ hd
  have hce : ContDiffAt ℝ 1 e (e.symm 0) := hz.symm ▸ hg
  refine ⟨e, rfl, hs, he, hg, hh, e.contDiffAt_symm ht hde hce, ?_⟩
  exact holder_fderiv_symm hβ ht hde hce (by rw [hz]; exact hh)

end SmoothDynamics.Pesin
