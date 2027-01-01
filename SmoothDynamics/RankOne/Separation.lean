/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.Radius
import Mathlib.Tactic.Ring

/-!
# Naturality of a spectral cut

An intertwiner preserves the retained and discarded summands. A strict
gap and bounds on powers rule out a nonzero off-diagonal block, first in
forward time and then in reverse time. A discarded eigenvalue is allowed
to lie exactly on the cutoff circle.
-/

@[expose] public section

open Filter Function
open scoped Topology

namespace SmoothDynamics.RankOne

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]

private theorem slightly_larger_rate {r s : ℝ}
    (hs : 0 ≤ s) (h : s * r < 1) : ∃ b, r < b ∧ s * b < 1 := by
  rcases hs.eq_or_lt with he | hs'
  · exact ⟨r + 1, lt_add_one _, by rw [← he, zero_mul]; exact zero_lt_one⟩
  have hr : r < 1 / s := (lt_div_iff₀ hs').mpr (by rwa [mul_comm])
  obtain ⟨b, hb, hb'⟩ := exists_between hr
  exact ⟨b, hb, by rw [mul_comm]; exact (lt_div_iff₀ hs').mp hb'⟩

/-- The orbit of an intertwiner, rescaled by the inverse target dynamics,
is constant. A strict gap forces its norm to tend to zero. -/
theorem vanishing_intertwiner {T : V ≃L[ℝ] V} {S : W ≃L[ℝ] W}
    {L : V →L[ℝ] W} (hL : Semiconj L T S)
    (hgap : gelfandRadius S.symm.toContinuousLinearMap * gelfandRadius T.toContinuousLinearMap < 1)
    (v : V) : L v = 0 := by
  obtain ⟨b, hb, hb'⟩ :=
    slightly_larger_rate (gelfandRadius_nonneg S.symm.toContinuousLinearMap) hgap
  have hb0 := (gelfandRadius_nonneg T.toContinuousLinearMap).trans_lt hb
  obtain ⟨D, _, hT⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt T.toContinuousLinearMap hb
  obtain ⟨C, s, hC, hs, hr, hS⟩ := jet_inverse_gap (T := S) hb0 hb'
  have hi : LeftInverse S.symm S := S.symm_apply_apply
  have hest (n : ℕ) : ‖L v‖ ≤ C * ‖L‖ * D * ‖v‖ * (s * b) ^ n := by
    have hh : (S.symm : W → W)^[n] (L ((T : V → V)^[n] v)) = L v := by
      rw [hL.iterate_right n v]
      exact hi.iterate n (L v)
    have h₁ : ‖(T : V → V)^[n] v‖ ≤ D * b ^ n * ‖v‖ := by
      rw [← clm_pow_iterate T n v]
      exact (T.toContinuousLinearMap ^ n).le_of_opNorm_le (hT n) v
    have h₂ := L.le_opNorm_of_le h₁
    calc
      ‖L v‖ = ‖(S.symm : W → W)^[n] (L ((T : V → V)^[n] v))‖ :=
        congrArg (fun w : W ↦ ‖w‖) hh.symm
      _ ≤ C * s ^ n * (‖L‖ * (D * b ^ n * ‖v‖)) :=
        (hS n (L ((T : V → V)^[n] v))).trans
          (mul_le_mul_of_nonneg_left h₂ (mul_nonneg hC (pow_nonneg hs n)))
      _ = _ := by rw [mul_pow]; ring
  have ht : Tendsto (fun n : ℕ ↦ C * ‖L‖ * D * ‖v‖ * (s * b) ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg hs hb0.le) hr).const_mul
        (C * ‖L‖ * D * ‖v‖)
  exact norm_eq_zero.mp (le_antisymm (ge_of_tendsto' ht hest) (norm_nonneg (L v)))

/-- The opposite off-diagonal block vanishes by reversal of time. -/
theorem vanishing_intertwiner_reverse {T : V ≃L[ℝ] V} {S : W ≃L[ℝ] W}
    {L : V →L[ℝ] W} (hL : Semiconj L T S)
    (hgap : gelfandRadius S.toContinuousLinearMap * gelfandRadius T.symm.toContinuousLinearMap < 1)
    (v : V) : L v = 0 := by
  have hi : Semiconj L T.symm S.symm :=
    hL.inverses_right T.apply_symm_apply S.symm_apply_apply
  exact vanishing_intertwiner (L := L) (T := T.symm) (S := S.symm) hi hgap v

variable {A B C D : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- Invariant splitting into the retained space and the discarded space at
a common threshold. These are data on the original, untruncated operator. -/
structure SpectralSplit (T : V ≃L[ℝ] V) (R : A ≃L[ℝ] A) (F : B ≃L[ℝ] B) (r : ℝ) where
  /-- Inclusion of the retained component. -/
  i : A →L[ℝ] V
  /-- Projection onto that component. -/
  p : V →L[ℝ] A
  /-- Inclusion of the discarded component. -/
  j : B →L[ℝ] V
  /-- Projection onto that component. -/
  q : V →L[ℝ] B
  split : ∀ v, i (p v) + j (q v) = v
  left : LeftInverse p i
  right : LeftInverse q j
  inclusion : Semiconj i R T
  projection : Semiconj p T R
  fast_inclusion : Semiconj j F T
  fast_projection : Semiconj q T F
  slow : gelfandRadius R.symm.toContinuousLinearMap * r < 1
  fast : gelfandRadius F.toContinuousLinearMap ≤ r

namespace SpectralSplit

variable {T : V ≃L[ℝ] V} {R : A ≃L[ℝ] A} {F : B ≃L[ℝ] B}
    {T' : W ≃L[ℝ] W} {R' : C ≃L[ℝ] C} {F' : D ≃L[ℝ] D} {r : ℝ}
    (X : SpectralSplit T R F r) (Y : SpectralSplit T' R' F' r)

/-- The projection fixes the image of the first derivative as soon as the
tangent map satisfies the retained spectral bound. -/
theorem fixes_tangent {G : W ≃L[ℝ] W} {U : W →L[ℝ] V} (h : Semiconj U G T)
    (hg : gelfandRadius G.symm.toContinuousLinearMap * r < 1) (w : W) :
    X.i (X.p (U w)) = U w := by
  have gap : gelfandRadius F.toContinuousLinearMap *
      gelfandRadius G.symm.toContinuousLinearMap < 1 := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left X.fast
      (gelfandRadius_nonneg G.symm.toContinuousLinearMap)).trans_lt hg
  have he : X.q (U w) = 0 :=
    vanishing_intertwiner_reverse (L := X.q.comp U) (T := G) (S := F)
      (X.fast_projection.comp_left h) gap w
  have hz := X.split (U w)
  rwa [he, map_zero, add_zero] at hz

/-- Restrict any linear change of jet coordinates. -/
noncomputable def induced (L : V →L[ℝ] W) : A →L[ℝ] C :=
  Y.p.comp (L.comp X.i)

variable {L : V →L[ℝ] W}

/-- Restricting an intertwiner agrees with applying it on the retained space. -/
theorem induced_inclusion (h : Semiconj L T T') (a : A) :
    Y.i (X.induced Y L a) = L (X.i a) :=
  Y.fixes_tangent (G := R) (U := L.comp X.i) (h.comp_left X.inclusion) X.slow a

/-- The projections commute with any intertwiner between the two returns. -/
theorem induced_projection (h : Semiconj L T T') (v : V) :
    X.induced Y L (X.p v) = Y.p (L v) := by
  have hgap : gelfandRadius R'.symm.toContinuousLinearMap *
      gelfandRadius F.toContinuousLinearMap < 1 :=
    (mul_le_mul_of_nonneg_left X.fast
      (gelfandRadius_nonneg R'.symm.toContinuousLinearMap)).trans_lt Y.slow
  have he : Y.p (L (X.j (X.q v))) = 0 :=
    vanishing_intertwiner (L := Y.p.comp (L.comp X.j)) (T := F) (S := R')
      (Y.projection.comp_left (h.comp_left X.fast_inclusion)) hgap (X.q v)
  calc
    X.induced Y L (X.p v) = Y.p (L (X.i (X.p v))) := rfl
    _ = Y.p (L (X.i (X.p v) + X.j (X.q v))) := by rw [map_add, map_add, he, add_zero]
    _ = Y.p (L v) := by rw [X.split v]

/-- The restricted map intertwines the two retained linear actions. -/
theorem induced_semiconj (h : Semiconj L T T') :
    Semiconj (X.induced Y L) R R' :=
  Y.projection.comp_left (h.comp_left X.inclusion)

/-- Invertibility is inherited on the retained subspace. -/
noncomputable def restrictEquiv (e : V ≃L[ℝ] W) (h : Semiconj e T T') : A ≃L[ℝ] C := by
  have h' : Semiconj e.symm T' T := h.inverse_left e.symm_apply_apply e.apply_symm_apply
  refine ContinuousLinearEquiv.equivOfInverse (X.induced Y e.toContinuousLinearMap)
    (Y.induced X e.symm.toContinuousLinearMap) ?_ ?_
  · intro a
    change X.p (e.symm (Y.i (X.induced Y e.toContinuousLinearMap a))) = a
    rw [X.induced_inclusion Y (L := e.toContinuousLinearMap) h a]
    exact (congrArg X.p (e.symm_apply_apply (X.i a))).trans (X.left a)
  · intro b
    change Y.p (e (X.i (Y.induced X e.symm.toContinuousLinearMap b))) = b
    rw [Y.induced_inclusion X (L := e.symm.toContinuousLinearMap) h' b]
    exact (congrArg Y.p (e.apply_symm_apply (Y.i b))).trans (Y.left b)

end SpectralSplit

end SmoothDynamics.RankOne
