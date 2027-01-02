/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.SplitEquation
public import SmoothDynamics.RankOne.CompactPlaqueFamily
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith

/-!
# A homeomorphic conjugacy in moving product coordinates

Solve the mixed equation in both directions. The two compositions
commute with the respective dynamics and have small displacements.
Uniqueness for the two self-comparisons makes the solutions inverse.
No injectivity radius for the conjugacy is postulated.
-/

@[expose] public section

open Metric Set Filter Function Topology

namespace SmoothDynamics.RankOne

variable {X S V : Type*} [MetricSpace X] [NormedAddCommGroup S] [NormedAddCommGroup V]

/-- Local product coordinates around the diagonal. Only existence of
a sufficiently small displacement is used for a nearby pair of points. -/
structure ProductNeighborhood (p : X → S × V → X) : Prop where
  center : ∀ x, p x 0 = x
  continuous : ∀ x, ∀ᶠ z in 𝓝 (x, (0 : S × V)), ContinuousAt (uncurry p) z
  cover : ∀ R : ℝ, 0 < R → ∃ ε : ℝ, 0 < ε ∧ ∀ x y, dist y x < ε →
    ∃ v, ‖v‖ ≤ R ∧ p x v = y

namespace ProductNeighborhood

variable {p : X → S × V → X} (P : ProductNeighborhood p)
    {R k : ℝ} {f g : X ≃ₜ X}

include P

/-- A commuting self-map sufficiently close to the identity is the
identity. Its displacement can be chosen without a continuity condition. -/
theorem commuting {ε : ℝ}
    (hcov : ∀ x y, dist y x < ε → ∃ v, ‖v‖ ≤ R ∧ p x v = y)
    (A : SplitEquation p f f R k) {u : X → X} (hu : Semiconj u f f)
    (h : ∀ x, dist (u x) x < ε) : ∀ x, u x = x := by
  choose w hw hw' using fun x ↦ hcov x (u x) (h x)
  have he : w = fun _ ↦ 0 := by
    refine A.unique hw (fun x ↦ by simpa using A.radius.le) ?_ ?_
    · intro x
      simpa only [hw'] using hu x
    · intro x
      simp only [P.center]
  intro x
  rw [← hw', he, P.center]

variable [CompactSpace X]

/-- Uniform control in a neighborhood of the zero section. -/
theorem small {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ x, ∀ v : S × V, ‖v‖ ≤ r →
      ContinuousAt (uncurry p) (x, v) ∧ dist (p x v) x < ε := by
  have h : UniformNear (fun x v ↦ ContinuousAt (uncurry p) (x, v) ∧ dist (p x v) x < ε) := by
    apply UniformNear.of_compact
    intro x
    have hc := (P.continuous x).self_of_nhds
    have he : dist (uncurry p (x, (0 : S × V))) (x, (0 : S × V)).1 < ε := by
      simpa only [uncurry_apply_pair, P.center, dist_self] using hε
    exact (P.continuous x).and ((hc.dist continuousAt_fst).eventually (gt_mem_nhds he))
  obtain ⟨r, hr, h⟩ := h
  refine ⟨r / 2, half_pos hr, fun x v hv ↦ h x v ?_⟩
  rw [mem_ball, dist_zero_right]
  exact hv.trans_lt (half_lt_self hr)

variable [CompleteSpace S] [CompleteSpace V]

/-- Uniform displacement tolerance for both off-diagonal equations.
The self-comparisons and the neighborhood are all that determine
the size needed to ensure invertibility. -/
theorem conjugacy_threshold (hR : 0 < R) (hk : k < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ d : ℝ, 0 < d ∧ ∀ f g : X ≃ₜ X, SplitEquation p f f R k → SplitEquation p g g R k →
      ∀ (A : SplitEquation p f g R k) (B : SplitEquation p g f R k),
        (∀ x, ‖A.step x 0‖ ≤ d) → (∀ x, ‖B.step x 0‖ ≤ d) →
        ∃ e : X ≃ₜ X, Semiconj e f g ∧ ∀ x, dist (e x) x < δ := by
  obtain ⟨ε, hε, hcov⟩ := P.cover R hR
  obtain ⟨r, hr, hs⟩ := P.small (lt_min hδ (half_pos hε))
  have hpos := lt_min hr hR
  refine ⟨(1 - k) * min r R, mul_pos (sub_pos.mpr hk) hpos, ?_⟩
  intro f g D D' A B ha hb
  obtain ⟨u, hu, he⟩ := A.exists_section hpos.le (min_le_right _ _) ha
  obtain ⟨v, hv, he'⟩ := B.exists_section hpos.le (min_le_right _ _) hb
  let c (x : X) := p x (u x)
  let b (x : X) := p x (v x)
  have hc (x) := hs x (u x) (le_trans (hu x) (min_le_left _ _))
  have hbc (x) := hs x (v x) (le_trans (hv x) (min_le_left _ _))
  have h₁ (x) : dist (c x) x < ε / 2 := (lt_min_iff.mp (hc x).2).2
  have h₂ (x) : dist (b x) x < ε / 2 := (lt_min_iff.mp (hbc x).2).2
  have hl : LeftInverse b c := by
    apply P.commuting hcov D (he'.comp_left he)
    intro x
    exact (dist_triangle (b (c x)) (c x) x).trans_lt (by linarith [h₂ (c x), h₁ x])
  have hr' : RightInverse b c := by
    apply P.commuting hcov D' (he.comp_left he')
    intro x
    exact (dist_triangle (c (b x)) (b x) x).trans_lt (by linarith [h₁ (b x), h₂ x])
  have c₁ : Continuous c := continuous_iff_continuousAt.mpr fun x ↦
    (hc x).1.comp (f := fun y ↦ (y, u y)) (continuousAt_id.prodMk u.continuous.continuousAt)
  have c₂ : Continuous b := continuous_iff_continuousAt.mpr fun x ↦
    (hbc x).1.comp (f := fun y ↦ (y, v y)) (continuousAt_id.prodMk v.continuous.continuousAt)
  exact ⟨⟨⟨c, b, hl, hr'⟩, c₁, c₂⟩, he, fun x ↦ (lt_min_iff.mp (hc x).2).1⟩

end ProductNeighborhood

end SmoothDynamics.RankOne
