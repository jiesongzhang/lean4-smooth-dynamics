/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.MarkedReturn
public import SmoothDynamics.RankOne.NeutralFreeness
public import SmoothDynamics.RankOne.ComparisonCoordinates

/-!
# The marked comparison on the neutral plaques

The two markings use the same group parameter. The quotient kernel
conditions give preservation of the base. The comparison intertwines
returns and left multiplication because both are defined on that common
model. Uniform submersion coordinates and fixed sections then give the
smoothness equivalence without assumptions on derivatives of the comparison.
-/

@[expose] public section

open Filter Function Topology
open scoped ContDiff

namespace SmoothDynamics.RankOne

variable {ι C D Y Z : Type*} {V E F : Type}
  [TopologicalSpace ι] [Group C] [TopologicalSpace C] [Group D]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedAddCommGroup F]

variable [CompactSpace ι] [ContinuousMul C]
  (P : NeutralMarking ι C E) (P' : NeutralMarking ι C F) (M : NeutralModel C D V)
  (y : ι → D → Y) (y' : ι → D → Z)

namespace NeutralMarking

omit [ContinuousMul C] in
theorem return_base : UniformNear (fun i x ↦
    P.projection M y i (P.returns M i x) = P.projection M y i x) := by
  refine (P.read_return M).mono fun i x hx ↦ ?_
  rw [projection, hx, M.trivial, projection]

theorem move_base : UniformNear (fun i p ↦
    P.projection M y i (P.moves M i p) = P.projection M y i p.2) := by
  refine (P.read_move M).mono fun i p hp ↦ ?_
  rw [projection, hp, map_mul, M.vertical, one_mul, projection]

/-- The only compatibility required of the two base charts is on a
neighborhood of the identity in the common model group. -/
theorem intertwining {b : ι → Y → Z}
    (hb : ∀ i, ∀ᶠ p : ι × C in 𝓝 (i, 1),
      y' p.1 (M.quotient p.2) = b p.1 (y p.1 (M.quotient p.2))) :
    PlaqueIntertwining (P.projection M y) (P.returns M) (P.moves M)
      (P'.projection M y') (P'.returns M) (P'.moves M) (P.comparison P') b := by
  have hh := P.read_comparison P'
  refine ⟨P.comparison_small P', ?_, ?_, ?_⟩
  · have ht : UniformNear (fun i x ↦
        y' i (M.quotient (P.read i x)) = b i (P.projection M y i x)) := by
      exact UniformNear.of_compact fun i ↦
        (continuousAt_fst.tendsto.prodMk_nhds (P.read_tendsto i)).eventually (hb i)
    refine (hh.and ht).mono fun i x h ↦ ?_
    rw [projection, h.1]
    exact h.2
  · refine ((P.read_return M).and hh).mono fun i x h ↦ ?_
    rw [comparison, h.1, returns, h.2]
  · have hs : UniformSmall (fun _ : ι ↦ (Prod.snd : V × E → E)) := by
      intro r hr
      refine ⟨r, hr, fun _ x hx ↦ ?_⟩
      simp only [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff] at hx ⊢
      exact hx.2
    refine ((P.read_move M).and (hh.comp hs)).mono fun i p h ↦ ?_
    rw [comparison, h.1, moves, h.2]

end NeutralMarking

variable [NormedAddCommGroup Y] [NormedAddCommGroup Z]
  [NormedSpace ℝ Y] [NormedSpace ℝ Z] [NormedSpace ℝ E] [NormedSpace ℝ F]

/-- Geometric regularity inputs in the original plaque charts. Only
the quotient and the vertical action use continuous plaque derivatives.
The generator and transport can be supplied by uniform estimates. -/
structure MarkedPlaqueRegularity (P : NeutralMarking ι C E) (M : NeutralModel C D V)
    (y : ι → D → Y) (σ : ι → ι) : Prop where
  dimension : Module.finrank ℝ E = Module.finrank ℝ Y + Module.finrank ℝ V
  center : ∀ i, y i 1 = 0
  quotient : ContinuousPlaqueDerivatives (P.projection M y)
  onto : ∀ i, Surjective (fderiv ℝ (P.projection M y i) 0)
  generator : UniformlySmooth (P.generator M σ)
  transport : UniformlySmooth (P.changeOrigin σ)
  move : ContinuousPlaqueDerivatives (P.moves M)

namespace MarkedPlaqueRegularity

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] {σ σ' : ι → ι}
  {P P' M y y'}

theorem plaque_return (A : MarkedPlaqueRegularity P M y σ)
    (hn : ∀ v, M.linear v = v → v = 0) :
    PlaqueReturn (P.projection M y) (P.returns M) (P.moves M) M.linear := by
  refine ⟨P.return_smooth M σ A.generator A.transport, A.move.smooth, P.move_zero M,
    P.return_base M y, P.move_base M y, ?_, P.covariance M, hn⟩
  exact compact_uniform_lower
    (L := fun i ↦ (fderiv ℝ (P.moves M i) 0).comp (ContinuousLinearMap.inl ℝ V E))
    ((A.move.differential.comp continuous_fst).clm_apply
      (continuous_snd.prodMk continuous_const)) (P.free_derivative M A.move.smooth)

omit [CompactSpace ι] [ContinuousMul C] [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
theorem projection_zero (A : MarkedPlaqueRegularity P M y σ) (i : ι) :
    P.projection M y i 0 = 0 := by
  rw [NeutralMarking.projection, P.read_zero, map_one, A.center]

/-- The comparison is uniformly smooth on the neutral plaques exactly
when its base comparison is uniformly smooth. All geometric hypotheses
refer to the two individual realizations. -/
theorem smooth_iff [FiniteDimensional ℝ F] [FiniteDimensional ℝ Y] [FiniteDimensional ℝ Z]
    (A : MarkedPlaqueRegularity P M y σ) (A' : MarkedPlaqueRegularity P' M y' σ')
    (hn : ∀ v, M.linear v = v → v = 0) {b : ι → Y → Z} (hb : ∀ i, ∀ᶠ p : ι × C in 𝓝 (i, 1),
      y' p.1 (M.quotient p.2) = b p.1 (y p.1 (M.quotient p.2))) :
    UniformlySmooth (P.comparison P') ↔ UniformlySmooth b :=
  (P.intertwining P' M y y' hb).smooth_iff (A.plaque_return hn) (A'.plaque_return hn)
    A.dimension A'.dimension A.quotient A.projection_zero A.onto
    A'.quotient A'.projection_zero A'.onto

end MarkedPlaqueRegularity

end SmoothDynamics.RankOne
