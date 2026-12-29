import PesinBridge.SequenceBounds

/-!
# Uniform gap sequences over all regular orbits

Choose one measurable radius on the whole manifold before selecting
any orbit. At a regular center the resulting globally defined maps in
adapted coordinates represent the original dynamics on the balls.
-/

open Set Metric Bundle MeasureTheory
open scoped ContDiff Manifold
open RenormalisationCLT.Pesin RenormalisationCLT.PesinCharts
open RenormalisationCLT.Pesin.Maldonado

namespace SmoothDynamics.Pesin.GapLinearData

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  [MeasurableSpace M] [BorelSpace M]
  {T : M ≃ₘ^1⟮I, I⟯ M} {μ : Measure M} {d du ds : ℕ} {σ a ε : ℝ}
  {C : CollaredTangentAtlas I μ} {J : E ≃L[ℝ] Eu d}
  (D : GapLinearData T.toHomeomorph.toMeasurableEquiv μ
    (C.coordinates.matrixDerivative J T) σ a ε du ds)

omit [I.Boundaryless] [FiniteDimensional ℝ E] [CompactSpace M] [IsRiemannianManifold I M] in
private theorem exists_regular_orbit (z : D.data.reg) :
    ∃ x : ℤ → D.data.reg, x 0 = z ∧ ∀ i, x (i + 1) = D.nextPoint (x i) := by
  let P : Equiv.Perm D.data.reg := {
    toFun := D.nextPoint
    invFun := fun y => ⟨T.symm y, (D.data.apply_mem_reg_iff (T.symm y)).mp (by
      change T (T.symm y) ∈ D.data.reg
      rw [T.apply_symm_apply]
      exact y.property)⟩
    left_inv := fun y => Subtype.ext (T.symm_apply_apply y)
    right_inv := fun y => Subtype.ext (T.apply_symm_apply y) }
  refine ⟨fun i => (P ^ i) z, by simp, fun i => ?_⟩
  dsimp only
  rw [add_comm, zpow_add, zpow_one]
  rfl

/-- Agreement data along an entire two-sided orbit. Only the radius
and the frame-comparison function vary along the orbit. -/
structure Realizes {K δ : ℝ} (B : ℝ) (ρ : M → ℝ) (z : D.data.reg)
    (S : GapSequence du ds (a - ε) (σ + ε) K δ) where
  x : ℤ → D.data.reg
  center : x 0 = z
  next : ∀ i, x (i + 1) = D.nextPoint (x i)
  linear : ∀ i, fderiv ℝ (S.F i) 0 = (D.step (x i)).toContinuousLinearMap
  dom : ∀ i, closedBall 0 (ρ (x i)) ⊆ (D.chart (x i)).source
  radial : ∀ i, ∀ p ∈ closedBall (0 : Coord du ds) (ρ (x i)),
    dist (D.chart (x i) 0) (D.chart (x i) p) ≤ B * D.data.K (x i) * ‖p‖ ∧
    ‖p‖ ≤ B * D.data.K (x i) * dist (D.chart (x i) 0) (D.chart (x i) p)
  step : ∀ i, ∀ p ∈ closedBall (0 : Coord du ds) (ρ (x i)),
    S.F i p ∈ (D.chart (x (i + 1))).source ∧
      T (D.chart (x i) p) = D.chart (x (i + 1)) (S.F i p)

variable [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

set_option maxHeartbeats 1600000 in
/-- A single operator bound works for every perturbation tolerance.
For each tolerance the radius is measurable on the base, and all points
in the invariant regular set admit extensions with that same radius. -/
theorem exists_gap_sequences [Nonempty M] {β : ℝ} (hT : IsC1PlusHolder I I β T)
    (hβ : 0 < β) (hβ' : β ≤ 1) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ δ > 0, ∃ B > (0 : ℝ), ∃ ρ : M → ℝ, Measurable ρ ∧
      (∀ x, 0 < ρ x ∧ ρ x ≤ 1 ∧ D.data.K x * ρ x ≤ 1) ∧
      (∀ x, Real.exp (-(ε / (β / 2))) * ρ x ≤ ρ (T x) ∧
        ρ (T x) ≤ Real.exp (ε / (β / 2)) * ρ x) ∧
      ∀ z : D.data.reg, ∃ S : GapSequence du ds (a - ε) (σ + ε) K δ,
        S.β = β / 2 ∧ Nonempty (D.Realizes B ρ z S) := by
  obtain ⟨K, hK, hF, hI⟩ := D.step_bounds T C.coordinates J
  obtain ⟨s, hs, B, hB, h⟩ := D.local_estimates hT hβ hβ'
  obtain ⟨G, hG⟩ := D.inverse_bound T C.coordinates J
  refine ⟨K, hK, fun δ hδ => ?_⟩
  obtain ⟨ρ, hρ, hr, ht, g, hg⟩ := exists_tempered_smooth_extensions
    T.toHomeomorph.toMeasurableEquiv D.data.measurable_K D.data.one_le_K
    D.data.K_apply_le D.data.K_symm_apply_le hβ hβ' hs hB.le hδ D.step D.rep
    G hG D.rep_zero D.rep_deriv (fun x p hp => (h x p hp).2.2.2.1)
    (fun x p hp => (h x p hp).2.2.2.2)
  refine ⟨B, hB, ρ, hρ, fun y => ⟨(hr y).1, (hr y).2.1.trans (min_le_left _ _),
    (hr y).2.2⟩, ht, fun z => ?_⟩
  obtain ⟨x, hx, hn⟩ := D.exists_regular_orbit z
  have hd (i : ℤ) : fderiv ℝ (g (x i)) 0 = (D.step (x i)).toContinuousLinearMap :=
    (hg (x i)).2.2.2.2.1
  have hi (i : ℤ) : fderiv ℝ (g (x i)).symm 0 = (D.step (x i)).symm.toContinuousLinearMap :=
    (hg (x i)).2.2.2.2.2.1
  let S : GapSequence du ds (a - ε) (σ + ε) K δ :=
    { F := fun i => g (x i)
      β := β / 2
      β_pos := by positivity
      β_le := by linarith
      K_one := hK
      δ_pos := hδ
      smooth := fun i => (hg (x i)).2.1
      inverse := fun i => (hg (x i)).2.2.1
      zero := fun i => (hg (x i)).2.2.2.1
      norm := fun i => by rw [hd i]; exact hF (x i)
      norm_inv := fun i => by rw [hi i]; exact hI (x i)
      fast := fun i u => by rw [hd i]; exact D.step_expand (x i) u
      slow := fun i v => by rw [hd i]; exact D.step_slow (x i) v
      lip := fun i => by rw [hd i]; exact (hg (x i)).2.2.2.2.2.2.1
      lip_inv := fun i => by rw [hi i]; exact (hg (x i)).2.2.2.2.2.2.2.1
      holder := fun i => (hg (x i)).2.2.2.2.2.2.2.2.1 }
  have hsub (i : ℤ) : closedBall (0 : Coord du ds) (ρ (x i)) ⊆ closedBall 0 s :=
    closedBall_subset_closedBall (((hr (x i)).2.1.trans (min_le_right _ _)).trans
      (half_le_self hs.le))
  refine ⟨S, rfl, ⟨⟨x, hx, hn, hd, fun i p hp => (h (x i) p (hsub i hp)).1,
    fun i p hp => (h (x i) p (hsub i hp)).2.1, ?_⟩⟩⟩
  intro i p hp
  have heq : S.F i p = D.rep (x i) p := (hg (x i)).1 p hp
  rw [heq, hn]
  exact (h (x i) p (hsub i hp)).2.2.1

end SmoothDynamics.Pesin.GapLinearData
