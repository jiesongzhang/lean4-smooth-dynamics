import PesinBridge.TangentGrowth
import PesinBridge.PairedAtlas
import PesinBridge.IteratedPlaque

/-!
# Forward control of the tangent vectors of a plaque

Read the two transported differentials in paired ordinary charts.
The inverse map controls the distance at the preceding step. All
estimates are relative to either of the two tangent lengths, with
one pair of constants for every parameter and tangent vector.
-/

open MeasureTheory Bundle Manifold
open scoped ContDiff Manifold NNReal
open RenormalisationCLT.Pesin RenormalisationCLT.Pesin.Maldonado

namespace InvariantGraphs.PairAtlas

local notation "I(" d ")" => 𝓘(ℝ, Eu d)

variable {k : ℕ} {M : Type} [MetricSpace M] [ChartedSpace (Eu k) M]
    [IsManifold I(k) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I(k) x)]
    [MeasurableSpace M] {μ : Measure M} {α : ℝ}
    {C : CollaredTangentAtlas I(k) μ} (A : PairAtlas C)

/-- The parameter differential at the transported point, in the chart selected
for its comparison with the transported center. -/
noncomputable def tangent (f : C1PlusHolderDiffeo I(k) M α) (L : ImmersedLeaf I(k) M α)
    (u : Eu L.dim) (j : ℕ) : Eu L.dim →L[ℝ] Eu k :=
  fderiv ℝ ((extChartAt I(k) (A.c (f^[j] (L.param 0)) (f^[j] (L.param u)))) ∘
    (f^[j] ∘ L.param)) u

/-- One application of the chart derivative advances the transported vector. -/
theorem tangent_succ (f : C1PlusHolderDiffeo I(k) M α) (L : ImmersedLeaf I(k) M α)
    (u : Eu L.dim) (j : ℕ) (v : Eu L.dim) :
    A.tangent f L u (j+1) v =
      A.J f (f^[j] (L.param 0)) (f^[j] (L.param u)) (A.tangent f L u j v) := by
  have h := A.J_comp f (f^[j] (L.param 0)) (iteratePlaque f L j).holder.1 u
  unfold tangent
  rw [Function.iterate_succ', Function.comp_assoc]
  exact DFunLike.congr_fun h v

variable [CompactSpace M] [IsRiemannianManifold I(k) M]
    [IsContinuousRiemannianBundle (Eu k) (fun x : M ↦ TangentSpace I(k) x)]

/-- Relative Hölder estimates at time zero propagate to every forward time
with an exponential loss independent of the parameter and tangent vector. -/
theorem orbit_tangent (f : C1PlusHolderDiffeo I(k) M α) (L : ImmersedLeaf I(k) M α)
    {H : ℝ} (hH : 0 ≤ H) :
    ∃ B D : ℝ, 0 ≤ B ∧ 0 < D ∧ ∀ u v : Eu L.dim,
      ‖A.tangent f L 0 0 v - A.tangent f L u 0 v‖ ≤
        H * dist (L.param 0) (L.param u) ^ α * ‖A.tangent f L 0 0 v‖ →
      ‖A.tangent f L 0 0 v - A.tangent f L u 0 v‖ ≤
        H * dist (L.param 0) (L.param u) ^ α * ‖A.tangent f L u 0 v‖ →
      ∀ j : ℕ,
        ‖A.tangent f L 0 j v - A.tangent f L u j v‖ ≤
          B * Real.exp (D * j) * dist (f^[j] (L.param 0)) (f^[j] (L.param u)) ^ α *
            ‖A.tangent f L 0 j v‖ ∧
        ‖A.tangent f L 0 j v - A.tangent f L u j v‖ ≤
          B * Real.exp (D * j) * dist (f^[j] (L.param 0)) (f^[j] (L.param u)) ^ α *
            ‖A.tangent f L u j v‖ := by
  obtain ⟨K, hK, hJ⟩ := A.exists_J_bound f
  obtain ⟨R, hR⟩ := RenormalisationCLT.Manifold.exists_lipschitzWith_of_contMDiff
    f.toHomeomorph.symm f.holder_symm.1
  let W := max K ((R : ℝ) ^ α)
  have hKW : K ≤ W := le_max_left _ _
  obtain ⟨B, D, hB, hD, hgrowth⟩ := exists_relative_growth (E := Eu k) (hK.trans hKW) hH
  refine ⟨B, D, hB, hD, ?_⟩
  intro u v hp hq
  let x (j : ℕ) := f^[j] (L.param 0)
  let y (j : ℕ) := f^[j] (L.param u)
  let d (j : ℕ) := dist (x j) (y j) ^ α
  have hd (j) : 0 ≤ d j := Real.rpow_nonneg dist_nonneg _
  have hstep (j : ℕ) : d j ≤ W * d (j+1) := by
    have h := hR.dist_le_mul (f.toHomeomorph (x j)) (f.toHomeomorph (y j))
    rw [Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply] at h
    have h' := Real.rpow_le_rpow dist_nonneg h f.β_pos.le
    rw [Real.mul_rpow R.coe_nonneg dist_nonneg] at h'
    have hx : f.toHomeomorph (x j) = x (j+1) := (Function.iterate_succ_apply' _ _ _).symm
    have hy : f.toHomeomorph (y j) = y (j+1) := (Function.iterate_succ_apply' _ _ _).symm
    rw [hx, hy] at h'
    exact h'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hd _))
  have hback (w : Eu L.dim) (j : ℕ) :
      ‖A.tangent f L w j v‖ ≤ W * ‖A.tangent f L w (j+1) v‖ := by
    rw [A.tangent_succ]
    exact ((hJ (x j) (f^[j] (L.param w))).2.1 _).trans
      (mul_le_mul_of_nonneg_right hKW (norm_nonneg _))
  exact hgrowth (fun j => A.tangent f L 0 j v) (fun j => A.tangent f L u j v) d
    (fun j => A.J f (x j) (x j)) (fun j => A.J f (x j) (y j)) hd hstep
    (fun j => A.tangent_succ f L 0 j v) (fun j => A.tangent_succ f L u j v)
    (fun j => (hJ (x j) (x j)).1.trans hKW) (fun j => (hJ (x j) (y j)).1.trans hKW)
    (fun j => (hJ (x j) (y j)).2.2.trans (mul_le_mul_of_nonneg_right hKW (hd j)))
    (hback 0) (hback u) hp hq

end InvariantGraphs.PairAtlas
