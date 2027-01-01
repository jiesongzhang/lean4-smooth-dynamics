/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.PeriodicLeaf

/-!
# Changing the periodic center

The jets for two returns can have different spectral decompositions.
A smooth change of coordinates intertwining the returns takes each
summand to its counterpart at the other center. The argument below
compares the two renormalized limits. Both leaf coordinates use the
same model space and the same cutoff.
-/

@[expose] public section

open Function Filter Topology
open scoped ContDiff

namespace SmoothDynamics.RankOne

universe u

variable {E U V : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {d : ℕ} {c : ℝ} {f g : E ≃ₜ E} {A : U ≃L[ℝ] U} {B : V ≃L[ℝ] V}
    {u J : E → U} {v K : E → V}

/-- Only the gap for the inverse return on the target is used here. -/
theorem ReturnJet.between [ProperSpace E] (h : ReturnJet f A u d c)
    (hJ : IsJetLimit f A u J) (hK : IsJetLimit g B v K)
    {k : E → E} {L : U →L[ℝ] V} (hk : Semiconj k f g) (hL : Semiconj L A B)
    (hgap : gelfandRadius B.symm.toContinuousLinearMap * c ^ d < 1)
    (hs : ∀ᶠ x in 𝓝 (0 : E), ContDiffAt ℝ ∞ (v ∘ k - L ∘ u) x)
    (hz : ∀ j < d, iteratedFDeriv ℝ j (v ∘ k - L ∘ u) 0 = 0) :
    ∀ x, K (k x) = L (J x) := by
  have hc := (norm_nonneg (fderiv ℝ f 0)).trans_lt h.derivative
  obtain ⟨D, s, hD, hs₀, hr, hb⟩ := jet_inverse_gap (T := B) (pow_pos hc d) hgap
  exact hJ.intertwines_of_finite_order hK k L hk hL h.smooth h.fixed h.attracts
    h.derivative h.rate hs hz hD hs₀ hr hb

/-- Representatives agreeing through degree d minus one have the same
limit. The second representative need not have a prescribed derivative
away from the origin. -/
theorem ReturnJet.same_limit [ProperSpace E] (h : ReturnJet f A u d c)
    (hJ : IsJetLimit f A u J) {w J' : E → U} (hJ' : IsJetLimit f A w J')
    (hs : ∀ᶠ x in 𝓝 (0 : E), ContDiffAt ℝ ∞ (w - u) x)
    (hz : ∀ j < d, iteratedFDeriv ℝ j (w - u) 0 = 0) : J' = J := by
  funext x
  exact h.between (g := f) hJ hJ' (k := id) (L := ContinuousLinearMap.id ℝ U)
    (fun _ ↦ rfl) (fun _ ↦ rfl) h.gap hs hz x

namespace ScalarJet

variable [FiniteDimensional ℝ E]

/-- Covariance for a map between centers, with two different return
operators. This is the functoriality of the full Taylor column. -/
theorem matrix_between (d : ℕ) {a b k : E → E}
    (ha : ContDiff ℝ ∞ a) (ha0 : a 0 = 0) (hb : ContDiff ℝ ∞ b) (hb0 : b 0 = 0)
    (hk : ContDiff ℝ ∞ k) (hk0 : k 0 = 0) (h : Semiconj k a b) :
    Semiconj (complexMatrix d hk hk0) (complexMatrix d ha ha0) (complexMatrix d hb hb0) := by
  intro z
  apply ContinuousLinearMap.ext
  intro q
  obtain ⟨y, rfl⟩ := jet_surjective E d q
  have he : pull ha ha0 (pull hk hk0 y) = pull hk hk0 (pull hb hb0 y) := by
    apply Subtype.ext
    funext x
    exact congrArg y.val (h x)
  simp only [complex_matrix_apply, action_jet, he]

variable {U' V' : Type u} [NormedAddCommGroup U'] [NormedSpace ℝ U']
    [NormedAddCommGroup V'] [NormedSpace ℝ V'] {A' : U' ≃L[ℝ] U'} {B' : V' ≃L[ℝ] V'}
    {T T' : ComplexColumn E d ≃L[ℝ] ComplexColumn E d}

/-- A full intertwiner induces an intertwiner of the two projected
Taylor columns, with a flat defect of the same order. -/
theorem flat_between (X : SpectralSplit T A A' (c ^ d))
    (Y : SpectralSplit T' B B' (c ^ d))
    {k : E ≃ₜ E} (hk : ContDiff ℝ ∞ k) (hi : ContDiff ℝ ∞ k.symm) (hk0 : k 0 = 0)
    (he : Semiconj (complexRepresentation d k hk hi hk0) T T') :
    ∃ L : U ≃L[ℝ] V, Semiconj L A B ∧
      ContDiff ℝ ∞ ((Y.p ∘ complexColumn E d) ∘ k - L ∘ (X.p ∘ complexColumn E d)) ∧
      ∀ j < d, iteratedFDeriv ℝ j
        ((Y.p ∘ complexColumn E d) ∘ k - L ∘ (X.p ∘ complexColumn E d)) 0 = 0 := by
  let S := (complexRepresentation d k hk hi hk0).restrictScalars ℝ
  have hS : Semiconj S T T' := he
  let L := X.restrictEquiv Y S hS
  let w := complexColumn E d
  have hw : ContDiff ℝ ∞ w := complex_column_smooth E d
  have hL : Semiconj L A B := X.induced_semiconj Y (L := S.toContinuousLinearMap) hS
  have hs : ContDiff ℝ ∞ (w ∘ k - S ∘ w) := (hw.comp hk).sub (S.contDiff.comp hw)
  have hdef : (Y.p ∘ w) ∘ k - L ∘ (X.p ∘ w) = Y.p ∘ (w ∘ k - S ∘ w) := by
    funext x
    have ht : L (X.p (w x)) = Y.p (S (w x)) :=
      X.induced_projection Y (L := S.toContinuousLinearMap) hS (w x)
    change Y.p (w (k x)) - L (X.p (w x)) = Y.p (w (k x) - S (w x))
    rw [ht, map_sub]
  refine ⟨L, hL, ?_, fun j hj ↦ ?_⟩
  · rw [hdef]
    exact Y.p.contDiff.comp hs
  · rw [hdef]
    exact flat_postcompose Y.p hs (complex_column_flat d hk hk0 hj)

/-- Equation (2.1) on two Euclidean leaf charts. The returns have the
same cutoff, but their retained subspaces can differ. -/
theorem covariance_between (hf : ContDiff ℝ ∞ f) (hfi : ContDiff ℝ ∞ f.symm)
    (hf0 : f 0 = 0) (hg : ContDiff ℝ ∞ g) (hgi : ContDiff ℝ ∞ g.symm)
    (hg0 : g 0 = 0)
    (X : SpectralSplit ((complexRepresentation d f hf hfi hf0).restrictScalars ℝ)
      A A' (c ^ d))
    (Y : SpectralSplit ((complexRepresentation d g hg hgi hg0).restrictScalars ℝ)
      B B' (c ^ d))
    (h : ReturnJet f A (X.p ∘ complexColumn E d) d c)
    (hJ : IsJetLimit f A (X.p ∘ complexColumn E d) J)
    (hK : IsJetLimit g B (Y.p ∘ complexColumn E d) K)
    (k : E ≃ₜ E) (hk : ContDiff ℝ ∞ k) (hi : ContDiff ℝ ∞ k.symm) (hk0 : k 0 = 0)
    (he : Semiconj k f g) :
    ∃ L : U ≃L[ℝ] V, Semiconj L A B ∧ ∀ x, K (k x) = L (J x) := by
  obtain ⟨L, hl, hs, hz⟩ := flat_between (k := k) X Y hk hi hk0
    (matrix_between d hf hf0 hg hg0 hk hk0 he)
  exact ⟨L, hl, h.between (g := g) (k := k) (L := L.toContinuousLinearMap) hJ hK he hl
    Y.slow (Eventually.of_forall fun _ ↦ hs.contDiffAt) hz⟩

end ScalarJet

end SmoothDynamics.RankOne
