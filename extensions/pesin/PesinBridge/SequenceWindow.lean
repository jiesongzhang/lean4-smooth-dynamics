import PesinBridge.SequenceBlock

/-!
# Comparing finite orbit segments with finite sequences of chart coordinates

A finite-scale comparison of two transverse patches does not require the
paired points to lie on the same entire leaf. Bounds are used only through
the depth of the patch. Each conversion loses at most the frame growth rate.
-/

open Set Metric Bundle MeasureTheory InvariantGraphs
open scoped ContDiff Manifold
open RenormalisationCLT.Pesin RenormalisationCLT.Pesin.Maldonado

namespace SmoothDynamics.Pesin.GapLinearData.Realizes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]
  {T : M ≃ₘ^1⟮I, I⟯ M} {μ : Measure M} {d du ds : ℕ} {σ a ε : ℝ}
  {C : CollaredTangentAtlas I μ} {J : E ≃L[ℝ] Eu d}
  {D : GapLinearData T.toHomeomorph.toMeasurableEquiv μ
    (C.coordinates.matrixDerivative J T) σ a ε du ds}
  {K δ B : ℝ} {ρ : M → ℝ} {z : D.data.reg}
  {S : GapSequence du ds (a - ε) (σ + ε) K δ}
  (A : D.Realizes B ρ z S) {η t R : ℝ} {y : M} {n : ℕ}

local notation "f" => T.toHomeomorph.toEquiv

/-- The ambient orbit is exactly represented by the coordinate orbit
for as long as the latter stays inside the balls of agreement. -/
theorem chart_past_eq {p : Coord du ds}
    (hp : ∀ i ≤ n, S.past p i ∈ closedBall 0 (ρ (A.x (-(i : ℤ))))) :
    D.chart (A.x (-(n : ℤ))) (S.past p n) = (f).symm^[n] (D.chart z p) := by
  induction n with
  | zero => simp [A.center, GapSequence.past]
  | succ n ih =>
    have he := (A.step _ _ (hp _ le_rfl)).2
    rw [show -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) by omega, S.past_step] at he
    rw [Function.iterate_succ_apply']
    apply (f).injective
    rw [Equiv.apply_symm_apply]
    exact he.trans (ih fun i hi => hp i (Nat.le_succ_of_le hi))

/-- A small model orbit at a sufficient exponential rate gives a
genuine orbit segment and a bound in the ambient distance. -/
theorem window_of_past {p : Coord du ds} (hB : 0 < B)
    (hρ : ∀ x, ρ (T x) ≤ Real.exp η * ρ x) (ht : η ≤ t) (hR : R ≤ ρ z)
    (hp : ∀ i ≤ n, ‖S.past p i‖ ≤ R * Real.exp (-t * i)) :
    ∀ i ≤ n, S.past p i ∈ closedBall 0 (ρ (A.x (-(i : ℤ)))) ∧
      D.chart (A.x (-(i : ℤ))) (S.past p i) = (f).symm^[i] (D.chart z p) ∧
      dist ((f).symm^[i] z) ((f).symm^[i] (D.chart z p)) ≤
        B * D.data.K z * R * Real.exp (-(t - ε) * i) := by
  have hR₀ : 0 ≤ R := by simpa using (norm_nonneg _).trans (hp 0 (Nat.zero_le n))
  have hmem : ∀ i ≤ n, S.past p i ∈ closedBall 0 (ρ (A.x (-(i : ℤ)))) := by
    intro i hi
    refine mem_closedBall_zero_iff.mpr ((hp i hi).trans (le_trans ?_ (A.past_radius hρ i)))
    rw [mul_comm R]
    exact mul_le_mul (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg ht) (Nat.cast_nonneg _))) hR hR₀ (Real.exp_pos _).le
  intro i hi
  have he := A.chart_past_eq (p := p) (n := i) (fun j hj => hmem j (hj.trans hi))
  refine ⟨hmem i hi, he, ?_⟩
  have hd := (A.radial _ _ (hmem i hi)).1
  rw [D.chart_zero, A.past_center, he] at hd
  have hK := zero_lt_one.trans_le (D.data.one_le_K z)
  have hk := A.past_frame i
  rw [A.past_center] at hk
  refine hd.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hk hB.le)
    (hp i hi) (norm_nonneg _) (by positivity)).trans_eq ?_)
  rw [show -(t - ε) * (i : ℝ) = ε * i + -t * i by ring, Real.exp_add]
  ring

/-- Pull the actual point back by its time zero chart to test the model
window. Membership of the point in the target suffices for this direction. -/
theorem dist_window_of_past (hB : 0 < B) (hρ : ∀ x, ρ (T x) ≤ Real.exp η * ρ x)
    (ht : η ≤ t) (hR : R ≤ ρ z) (hy : y ∈ (D.chart z).target)
    (hp : ∀ i ≤ n, ‖S.past ((D.chart z).symm y) i‖ ≤ R * Real.exp (-t * i)) :
    ∀ i ≤ n, let q := S.past ((D.chart z).symm y) i
      q ∈ closedBall 0 (ρ (A.x (-(i : ℤ)))) ∧
      D.chart (A.x (-(i : ℤ))) q = (f).symm^[i] y ∧
      dist ((f).symm^[i] y) ((f).symm^[i] z) ≤
        B * D.data.K z * R * Real.exp (-(t - ε) * i) := by
  intro i hi
  have h := A.window_of_past hB hρ ht hR hp i hi
  rw [(D.chart z).right_inv hy, dist_comm] at h
  exact h

variable [hM : IsRiemannianManifold I M]

include hM in
/-- Coordinate identification and decay at every depth of a finite
ambient tube, including membership of the initial point in the chart. -/
theorem past_window_of_dist (hB : 0 < B) (hρ : ∀ x, ρ (T x) ≤ Real.exp η * ρ x)
    (ht : η + ε ≤ t) (hR : B * D.data.K z * R < ρ z)
    (hy : ∀ i ≤ n, dist ((f).symm^[i] y) ((f).symm^[i] z) ≤ R * Real.exp (-t * i)) :
    y ∈ (D.chart z).target ∧ ∀ i ≤ n, let q := S.past ((D.chart z).symm y) i
      q ∈ ball 0 (ρ (A.x (-(i : ℤ)))) ∧
      D.chart (A.x (-(i : ℤ))) q = (f).symm^[i] y ∧
      ‖q‖ ≤ B * D.data.K z * R * Real.exp (-(t - ε) * i) := by
  have h i (hi : i ≤ n) := A.past_of_dist_window (y := y) hB hρ ht hR i
    (fun j hj => by rw [dist_comm]; exact hy j (hj.trans hi))
  refine ⟨?_, h⟩
  obtain ⟨hm, he, _⟩ := h 0 (Nat.zero_le _)
  have hmem := (D.chart _).map_source (A.dom _ (ball_subset_closedBall hm))
  rw [he] at hmem
  simpa only [Nat.cast_zero, neg_zero, Function.iterate_zero_apply, A.center] using hmem

end SmoothDynamics.Pesin.GapLinearData.Realizes
