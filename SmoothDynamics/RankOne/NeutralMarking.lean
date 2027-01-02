/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CompactPlaqueFamily
public import Mathlib.Topology.Algebra.Group.Basic

/-!
# Marked coordinates on a neutral plaque

The neutral model group acts in two topological parametrizations. We use
only its multiplication, the action of the chosen element, the quotient
homomorphism and the vertical one-parameter subgroups. The markings do
not need to be differentiable.
-/

@[expose] public section

open Filter Function Topology
open scoped ContDiff

namespace SmoothDynamics.RankOne

variable {ι C D V E F Y Z : Type*}
  [TopologicalSpace ι] [Group C] [TopologicalSpace C] [Group D]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- Data on the model neutral group. The exponential is only required
on the vertical subspace and only its restriction to lines is additive
in the group parameter. -/
structure NeutralModel (C D V : Type*) [Group C] [TopologicalSpace C] [Group D]
    [NormedAddCommGroup V] [NormedSpace ℝ V] where
  map : C →* C
  quotient : C →* D
  exp : V → C
  linear : V →L[ℝ] V
  map_cont : Continuous map
  exp_cont : ContinuousAt exp 0
  exp_zero : exp 0 = 1
  exp_free : ∀ᶠ v in 𝓝 (0 : V), exp v = 1 → v = 0
  line : ∀ (v : V) (t s : ℝ), exp ((t + s) • v) = exp (t • v) * exp (s • v)
  vertical : ∀ v, quotient (exp v) = 1
  trivial : ∀ c, quotient (map c) = quotient c
  covariance : ∀ v, map (exp v) = exp (linear v)

/-- A parametrization by the model group on each plaque with jointly
continuous local coordinates at the centers. -/
structure NeutralMarking (ι C E : Type*) [TopologicalSpace ι] [Group C] [TopologicalSpace C]
    [NormedAddCommGroup E] where
  mark : ι → C → E
  read : ι → E → C
  center : ∀ i, mark i 1 = 0
  mark_cont : ∀ i, ∀ᶠ p in 𝓝 (i, 1), ContinuousAt (uncurry mark) p
  read_cont : ∀ i, ∀ᶠ p in 𝓝 (i, 0), ContinuousAt (uncurry read) p
  read_mark : ∀ i, ∀ᶠ p : ι × C in 𝓝 (i, 1), read p.1 (mark p.1 p.2) = p.2
  mark_read : ∀ i, ∀ᶠ p : ι × E in 𝓝 (i, 0), mark p.1 (read p.1 p.2) = p.2

namespace NeutralMarking

variable (P : NeutralMarking ι C E) (P' : NeutralMarking ι C F) (M : NeutralModel C D V)

theorem read_zero (i) : P.read i 0 = 1 := by
  have h : P.read i (P.mark i 1) = 1 := (P.read_mark i).self_of_nhds
  rwa [P.center] at h

theorem mark_tendsto (i) : Tendsto (uncurry P.mark) (𝓝 (i, 1)) (𝓝 0) := by
  simpa only [uncurry_apply_pair, P.center] using (P.mark_cont i).self_of_nhds.tendsto

theorem read_tendsto (i) : Tendsto (uncurry P.read) (𝓝 (i, 0)) (𝓝 1) := by
  simpa only [uncurry_apply_pair, P.read_zero] using (P.read_cont i).self_of_nhds.tendsto

/-- The marked comparison is the identity in the model parameter. -/
def comparison (i : ι) (x : E) : F := P'.mark i (P.read i x)

/-- The quotient written in a chosen base chart. -/
def projection (y : ι → D → Y) (i : ι) (x : E) : Y :=
  y i (M.quotient (P.read i x))

/-- Return to the chosen origin after applying the model automorphism. -/
def returns (i : ι) (x : E) : E := P.mark i (M.map (P.read i x))

/-- The vertical action is by left multiplication. -/
def moves (i : ι) (p : V × E) : E := P.mark i (M.exp p.1 * P.read i p.2)

theorem return_zero (i) : P.returns M i 0 = 0 := by
  simp only [returns, P.read_zero, map_one, P.center]

theorem move_zero (i) : P.moves M i 0 = 0 := by
  simp only [moves, Prod.fst_zero, Prod.snd_zero, M.exp_zero, one_mul, P.read_zero, P.center]

theorem orbit (i) (v : V) : P.moves M i (v, 0) = P.mark i (M.exp v) := by
  simp only [moves, P.read_zero, mul_one]

theorem read_orbit (i) : ∀ᶠ v in 𝓝 (0 : V), P.read i (P.moves M i (v, 0)) = M.exp v := by
  have ht : Tendsto M.exp (𝓝 0) (𝓝 1) := M.exp_zero ▸ M.exp_cont.tendsto
  have hp := (tendsto_const_nhds (x := i)).prodMk_nhds ht
  filter_upwards [hp.eventually (P.read_mark i)] with v hv
  rw [P.orbit]
  exact hv

/-- The change of origin removes the translation part of the return. -/
theorem covariance (i) :
    ∀ᶠ v in 𝓝 (0 : V), P.returns M i (P.moves M i (v, 0)) =
      P.moves M i (M.linear v, 0) := by
  filter_upwards [P.read_orbit M i] with v hv
  rw [returns, hv, M.covariance, P.orbit]

theorem comparison_zero (i) : P.comparison P' i 0 = 0 := by
  rw [comparison, P.read_zero, P'.center]

variable [CompactSpace ι]

theorem comparison_small : UniformSmall (P.comparison P') := by
  refine UniformSmall.of_compact (fun i ↦ ?_) (P.comparison_zero P')
  rw [ContinuousAt, uncurry_apply_pair, P.comparison_zero]
  exact (P'.mark_tendsto i).comp (continuousAt_fst.tendsto.prodMk_nhds (P.read_tendsto i))

theorem read_comparison :
    UniformNear (fun i x ↦ P'.read i (P.comparison P' i x) = P.read i x) := by
  refine UniformNear.of_compact (fun i ↦ ?_)
  exact (continuousAt_fst.tendsto.prodMk_nhds (P.read_tendsto i)).eventually (P'.read_mark i)

theorem read_return : UniformNear (fun i x ↦ P.read i (P.returns M i x) = M.map (P.read i x)) := by
  refine UniformNear.of_compact (fun i ↦ ?_)
  have h : Tendsto M.map (𝓝 1) (𝓝 1) := by simpa using M.map_cont.tendsto 1
  exact (continuousAt_fst.tendsto.prodMk_nhds (h.comp (P.read_tendsto i))).eventually
    (P.read_mark i)

theorem read_move [ContinuousMul C] :
    UniformNear (fun i p ↦ P.read i (P.moves M i p) = M.exp p.1 * P.read i p.2) := by
  refine UniformNear.of_compact (fun i ↦ ?_)
  have hv : Tendsto (fun p : ι × (V × E) ↦ M.exp p.2.1) (𝓝 (i, 0)) (𝓝 1) :=
    (show Tendsto M.exp (𝓝 0) (𝓝 1) by simpa only [M.exp_zero] using M.exp_cont.tendsto).comp
      (continuous_snd.fst.tendsto (i, 0))
  have hp : Tendsto (fun p : ι × (V × E) ↦ (p.1, p.2.2)) (𝓝 (i, 0)) (𝓝 (i, 0)) :=
    (continuous_fst.prodMk continuous_snd.snd).tendsto (i, 0)
  have hx : Tendsto (fun p : ι × (V × E) ↦ P.read p.1 p.2.2) (𝓝 (i, 0)) (𝓝 1) :=
    (P.read_tendsto i).comp hp
  have h := hv.mul hx
  rw [one_mul] at h
  exact (continuousAt_fst.tendsto.prodMk_nhds h).eventually (P.read_mark i)

end NeutralMarking

end SmoothDynamics.RankOne
