/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarseRay
public import SmoothDynamics.RankOne.CoarseSpectral

/-!
# One full direction and its signed model estimates

The same contracting step is used for regularizing all endpoint
projections and for generating the short contractions on the
resulting slope plaques.
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped ContDiff

namespace SmoothDynamics.RankOne.Coarse

variable {X E V W : Type*} [MetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {R : ℕ → X → E → E} {N : ℕ} {p : X → E → X} {e : X → W}

/-- Data on one side of the original stable/unstable decomposition.
All differentiability hypotheses are on the full plaques. -/
structure Direction (e : X → W) (p : X → E → X) (R : ℕ → X → E → E) (N : ℕ) where
  selectors : Endpoints R N
  F : Equiv.Perm X
  contraction : Forward e p R N F
  backward : X → E → E
  regular : Germ backward
  inverse : Inverts backward contraction.c
  d : Set X
  dense : Dense d
  shift : d → d
  covers : Semiconj Subtype.val shift F
  cycles : ∀ x, ∃ n : ℕ, 0 < n ∧ shift^[n] x = x

/-- Spectral and Hölder estimates before the new smooth coordinates
are chosen. This does not involve the short contraction. -/
def ModelRate (g : X → X) (e : X → W) (p : X → E → X) (R : ℕ → X → E → E)
    (i : ℕ) (T : V →L[ℝ] V) : Prop :=
  gelfandRadius T < 1 ∧ Nonempty (ModelPlaque g e (projected p R i) T)

namespace Direction

variable (D : Direction e p R N)

include D in
theorem returns : Returns R N D.d :=
  ⟨D.F, D.shift, D.contraction.c, D.backward, D.contraction.q, D.covers, D.cycles,
    D.contraction.step, D.contraction.small, D.regular, D.inverse⟩

theorem split [FiniteDimensional ℝ E]
    (h : ∀ i : Fin N, ∀ x : D.d, Wall R i.val x.val) :
    ∃ U, Splitting R N U :=
  D.selectors.split D.dense D.returns (fun i hi ↦ h ⟨i, hi⟩)

theorem split_of_spectral [FiniteDimensional ℝ E] {Z : Fin N → D.d → Type*}
    [∀ i x, NormedAddCommGroup (Z i x)]
    (h : ∀ i : Fin N, ∀ x : D.d, Nonempty (SpectralWall R i.val x.val (Z i x))) :
    ∃ U, Splitting R N U :=
  D.split fun i x ↦ (h i x).elim SpectralWall.extension

omit [MetricSpace X] [NormedSpace ℝ W] in
private theorem inverse_commutes (F g : Equiv.Perm X) (hc : Function.Commute F g) :
    Function.Commute F g.symm := by
  intro x
  apply g.injective
  rw [← hc, g.apply_symm_apply, g.apply_symm_apply]

private theorem eventually_cond {P : Prop} {Q : ℝ → Prop}
    (h : P → ∀ᶠ a in 𝓝[>] (0 : ℝ), Q a) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), P → Q a := by
  by_cases hp : P
  · exact (h hp).mono fun _ ha _ ↦ ha
  · exact Eventually.of_forall fun _ h' ↦ (hp h').elim

/-- The ray conditions are simultaneous with any other condition
which holds for sufficiently small positive scales. -/
theorem choose_scale {J : Type*} [NormedAddCommGroup J] [NormedSpace ℝ J]
    {i : ℕ} {v : X → E → E} (S : Slice R i v J) (hi : i < N)
    {g : Equiv.Perm X} (hc : Function.Commute D.F g) {χ : ℝ} {T : V →L[ℝ] V}
    (hs : χ < 0 → ModelRate g e p R i T)
    (hu : 0 < χ → ModelRate g.symm e p R i T)
    {Q : ℝ → Prop} (hq : ∀ᶠ a in 𝓝[>] (0 : ℝ), Q a) :
    ∃ a : ℝ, 0 < a ∧ Q a ∧
      (χ < 0 → ContractingRay g e (S.plaque p a) T) ∧
      (0 < χ → ContractingRay g.symm e (S.plaque p a) T) := by
  have h₁ := eventually_cond (fun h ↦ D.contraction.ray S hi hc (hs h).1 (hs h).2)
  have h₂ := eventually_cond (fun h ↦ D.contraction.ray S hi
    (inverse_commutes D.F g hc) (hu h).1 (hu h).2)
  exact (show ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a from self_mem_nhdsWithin).and
    (hq.and (h₁.and h₂)) |>.exists

end Direction


end SmoothDynamics.RankOne.Coarse
