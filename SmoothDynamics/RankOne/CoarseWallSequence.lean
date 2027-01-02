/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarseDecay
public import SmoothDynamics.RankOne.CoarsePowers

/-!
# Periodic wall extensions from marked full returns

At a periodic center we work on the intersection of the previously
deleted kernels, while the smooth chart changes still act on the
entire stable space. Neither a smooth inverse nor a new chart on the
parent is supplied by the hypotheses.
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped ContDiff

namespace SmoothDynamics.RankOne.Coarse

variable {X Z E W : Type*} [MetricSpace X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {N : ℕ} {p : X → E → X} {e : X → W}

/-- Wall elements fixing a periodic center, with their model operator
estimates. The sequence may depend on the center and endpoint. -/
structure WallSequence (M : Marked e p Z N) (i : Fin N) (x : X) where
  D : ℕ → Z ≃L[ℝ] Z
  preserves : ∀ n, M.L.Preserved (D n)
  commutes : ∀ n, Function.Commute (D n) M.A
  smooth : ∀ n, ContDiff ℝ ∞ (M.H.change id (D n) x)
  inverse : ∀ n, ContDiff ℝ ∞ (M.H.change id (D n) x).symm
  bounds : WallBounds M.L i D

namespace WallSequence

variable {M : Marked e p Z N} {i : Fin N} {x : X} (S : WallSequence M i x)

theorem commutes_power (n m : ℕ) :
    Semiconj (M.H.change id (S.D n) x)
      (M.H.change id (M.A ^ m) x) (M.H.change id (M.A ^ m) x) := by
  intro w
  obtain ⟨z, rfl⟩ := (M.H.chart x).surjective w
  simp only [M.H.change_apply, id_eq]
  have he (u : Z) : (M.A ^ m) u = M.A^[m] u := by
    change (M.A ^ m).toContinuousLinearMap u = _
    rw [clm_pow_equiv, clm_pow_iterate]
  rw [he, he, (S.commutes n).iterate_right m z]

include S in
/-- Produce the full periodic data consumed by the jet argument from
one period of the moving center and the model operator estimates. -/
theorem spectral (hx : x ∈ M.d) :
    Nonempty (SpectralWall M.R i.val x (M.L.remaining i)) := by
  obtain ⟨m, hm, hx'⟩ := M.cycles x hx
  obtain ⟨hf, hi, hr⟩ := M.return_smooth x hm hx'
  let hA := M.preserves.power m
  refine ⟨M.H.change id (M.A ^ m) x, hf, hi, M.H.change_zero _ _ _,
    M.H.attracts x M.stable hm, hr, M.L.restrict i (M.A ^ m) hA,
    M.L.param i M.H x, M.L.keep i, M.L.parametrizes i M.H x, M.L.param_zero i M.H x,
    (M.L.param_cont i M.H x).continuousAt, M.L.restrict_zero _ _ _,
    M.L.param_conjugates _ _ _ _ _, ?_, ?_, (M.L.keep_continuous i).continuousAt,
    M.L.keep_zero i, fun n ↦ M.L.restrict i (S.D n) (S.preserves n),
    fun n ↦ M.H.change id (S.D n) x, S.smooth, S.inverse,
    fun n ↦ M.L.param_conjugates _ _ _ _ _, fun n ↦ S.commutes_power n m,
    fun n ↦ M.L.restrict_keep _ _ _, ?_, ?_⟩
  · obtain ⟨B, q, hb, hq, hq', hd⟩ := model_decay M.stable hm
    refine ⟨B, q, hb, hq, hq', fun n u v ↦ ?_⟩
    let A := M.L.restrict i (M.A ^ m) hA
    change ‖(A^[n] u).val - (A^[n] v).val‖ ≤ B * q ^ n * ‖u.val - v.val‖
    unfold A
    rw [M.L.restrict_iterate, M.L.restrict_iterate]
    exact hd n _ _
  · obtain ⟨L, hl, hL⟩ := M.H.holder 1 one_pos
    exact ⟨1, L, M.H.θ, one_pos, hl.le, M.H.pos, M.H.small.le,
      fun u v hu hv ↦ hL x u.val hu v.val hv⟩
  · obtain ⟨d, h⟩ := S.bounds.polynomial
    exact ⟨d, fun z ↦ h z.val⟩
  · exact S.bounds.fast

include S in
theorem wall [FiniteDimensional ℝ E] (hx : x ∈ M.d) : Wall M.R i.val x :=
  (S.spectral hx).elim SpectralWall.extension

end WallSequence

/-- Smooth splitting from a single bi-Hölder marking, one contracting
element, and sequences of wall returns at the periodic centers. -/
theorem Marked.split [CompactSpace X] [FiniteDimensional ℝ E] (M : Marked e p Z N)
    (x₀ : X) (h : ∀ i : Fin N, ∀ x ∈ M.d, Nonempty (WallSequence M i x)) :
    ∃ U, Splitting M.R N U :=
  (M.direction x₀).split fun i x ↦ (h i x.val x.property).elim fun S ↦ S.wall x.property


end SmoothDynamics.RankOne.Coarse
