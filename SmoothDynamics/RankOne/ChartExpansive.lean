/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.HyperbolicCharts
public import SmoothDynamics.RankOne.Expansivity
import Mathlib.Tactic.Linarith

/-!
# Expansivity from the split equation

Every uniformly close pair of full orbits admits displacements of
arbitrarily small norm. At each step the preceding and following
points control the two components of the current displacement.
-/

@[expose] public section

open Metric Set Function Filter Topology

namespace SmoothDynamics.RankOne

variable {X S V : Type*} [MetricSpace X] [CompactSpace X]
    [NormedAddCommGroup S] [NormedAddCommGroup V]
    {p : X → S × V → X} {R k : ℝ} {f : X ≃ₜ X}

omit [CompactSpace X] in
private theorem forward_close {e : Equiv.Perm X} {ε : ℝ} {x y : X}
    (h : ∀ n : ℕ, dist (e^[n] x) (e^[n] y) < ε)
    (h' : ∀ n : ℕ, dist (e.symm^[n] x) (e.symm^[n] y) < ε) :
    ∀ n : ℕ, dist (e.symm^[n] (e x)) (e.symm^[n] (e y)) < ε := by
  intro n
  cases n with
  | zero => exact h 1
  | succ n =>
    rw [iterate_succ_apply, iterate_succ_apply, e.symm_apply_apply, e.symm_apply_apply]
    exact h' n

namespace SplitEquation

variable (D : SplitEquation p f f R k)

include D

omit [CompactSpace X] in
private theorem adjacent (P : ProductNeighborhood p) {x : X} {v w : S × V} {r : ℝ}
    (hr : r ≤ R) (hv : ‖v‖ ≤ r) (hw : ‖w‖ ≤ r) (h : f (p x v) = p (f x) w) :
    ‖w.1‖ ≤ k * r ∧ ‖v.2‖ ≤ k * r := by
  have hz : D.step x 0 = 0 := by
    have he := (D.equation x 0 (mem_closedBall_self D.radius.le)).mp (by simp [P.center])
    exact he
  have hh : ‖(v, w)‖ ≤ r := by rw [Prod.norm_def]; exact max_le hv hw
  have hm : (v, w) ∈ closedBall 0 R := by simpa [mem_closedBall] using hh.trans hr
  have ha := D.contract x _ hm _ (mem_closedBall_self D.radius.le)
  rw [(D.equation x _ hm).mp h, hz, dist_zero_right, dist_zero_right, Prod.norm_def] at ha
  exact max_le_iff.mp (ha.trans (mul_le_mul_of_nonneg_left hh D.nonneg))

/-- The self-comparison alone implies expansivity. -/
theorem expansive (P : ProductNeighborhood p) : ∃ δ, ExpansiveAt f.toEquiv δ := by
  obtain ⟨δ, hδ, hcov⟩ := P.cover R D.radius
  let e := f.toEquiv
  let L := fun x y ↦ (∀ n : ℕ, dist (e^[n] x) (e^[n] y) < δ) ∧
    (∀ n : ℕ, dist (e.symm^[n] x) (e.symm^[n] y) < δ)
  have hsmall (n : ℕ) : ∀ x y, L x y → ∃ v, ‖v‖ ≤ k ^ n * R ∧ p x v = y := by
    induction n with
    | zero =>
      intro x y h
      rw [pow_zero, one_mul]
      exact hcov _ _ (by rw [dist_comm]; exact h.1 0)
    | succ n ih =>
      intro x y h
      obtain ⟨v, hv, he⟩ := ih x y h
      obtain ⟨u, hu, he'⟩ := ih (f.symm x) (f.symm y)
        ⟨forward_close (e := e.symm) h.2 h.1, fun m ↦ h.2 (m + 1)⟩
      obtain ⟨w, hw, he''⟩ := ih (f x) (f y)
        ⟨fun m ↦ h.1 (m + 1), forward_close (e := e) h.1 h.2⟩
      have hr : k ^ n * R ≤ R :=
        mul_le_of_le_one_left D.radius.le (pow_le_one₀ D.nonneg D.rate.le)
      have h₁ := D.adjacent P (x := f.symm x) hr hu hv (by rw [he', f.apply_symm_apply,
        f.apply_symm_apply, he])
      have h₂ := D.adjacent P (x := x) hr hv hw (by rw [he, he''])
      refine ⟨v, ?_, he⟩
      rw [Prod.norm_def, pow_succ', mul_assoc]
      exact max_le h₁.1 h₂.2
  refine ⟨δ, hδ, fun x y h h' ↦ ?_⟩
  by_contra hne
  obtain ⟨r, hr, hs⟩ := P.small (dist_pos.mpr (Ne.symm hne))
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one D.nonneg D.rate).mul_const R
  rw [zero_mul] at ht
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hr)).exists
  obtain ⟨v, hv, he⟩ := hsmall n x y ⟨h, h'⟩
  have he' := (hs x v (hv.trans hn.le)).2
  rw [he] at he'
  exact lt_irrefl _ he'

end SplitEquation

variable {T : Type*} [TopologicalSpace T] [NormedSpace ℝ S] [NormedSpace ℝ V]
    {A : BlockModel S V} {F : T → X ≃ₜ X} {a : T}

/-- No expansivity hypothesis is needed at the reference parameter. -/
theorem HyperbolicCharts.expansive (C : HyperbolicCharts p A F a) :
    ∃ δ, ExpansiveAt (F a).toEquiv δ := by
  have hε := half_pos (sub_pos.mpr A.rate_lt_one)
  obtain ⟨_, _, h⟩ := C.split_near hε (by linarith [A.rate_lt_one])
  obtain ⟨D, _⟩ := h.self_of_nhds
  exact D.expansive C.neighborhood

end SmoothDynamics.RankOne
