import PesinBridge.SequenceAtlas
import PesinBridge.SequencePast
import PesinBridge.Tube

/-!
# Tracking genuine fast tubes through the cutoff charts

The ambient tube bound forces the past orbit into the ball of agreement
at each time. The extended maps then give the true backward coordinates
for every point of the tube, with a loss of only the frame growth rate.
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
  (A : D.Realizes B ρ z S) {η t R : ℝ} {y w : M}

local notation "f" => T.toHomeomorph.toEquiv

theorem past_center (n : ℕ) : (A.x (-(n : ℤ)) : M) = (f).symm^[n] z := by
  induction n with
  | zero => simp [A.center]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih]
    apply (f).injective
    rw [Equiv.apply_symm_apply]
    change (D.nextPoint _ : M) = _
    rw [← A.next, show -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) by omega]

theorem past_frame (n : ℕ) :
    D.data.K (A.x (-(n : ℤ))) ≤ Real.exp (ε * n) * D.data.K z := by
  rw [A.past_center]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Nat.cast_succ, mul_add, mul_one, add_comm,
      Real.exp_add, mul_assoc]
    exact (D.data.K_symm_apply_le _).trans (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le)

theorem past_radius (hρ : ∀ x, ρ (T x) ≤ Real.exp η * ρ x) (n : ℕ) :
    Real.exp (-η * n) * ρ z ≤ ρ (A.x (-(n : ℤ))) := by
  rw [A.past_center]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Nat.cast_succ, mul_add, mul_one, add_comm,
      Real.exp_add, mul_assoc, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    refine ih.trans ?_
    simpa using hρ (T.symm ((f).symm^[n] z))

variable [hM : IsRiemannianManifold I M]

include hM in
private theorem chart_point (hB : 0 < B) (hρ : ∀ x, ρ (T x) ≤ Real.exp η * ρ x)
    (ht : η + ε ≤ t) (hR : B * D.data.K z * R < ρ z)
    (n : ℕ) (hy : ∀ i ≤ n, dist ((f).symm^[i] z) ((f).symm^[i] y) ≤ R * Real.exp (-t * i)) :
    ∃ p ∈ ball (0 : Coord du ds) (ρ (A.x (-(n : ℤ)))),
      D.chart (A.x (-(n : ℤ))) p = (f).symm^[n] y ∧
      ‖p‖ ≤ B * D.data.K z * R * Real.exp (-(t - ε) * n) := by
  let i := -(n : ℤ)
  have hK : 0 < B * D.data.K (A.x i) :=
    mul_pos hB (zero_lt_one.trans_le (D.data.one_le_K _))
  have hR0 : 0 ≤ R := by simpa using dist_nonneg.trans (hy 0 (Nat.zero_le n))
  have hB' : 0 < D.data.K z := zero_lt_one.trans_le (D.data.one_le_K _)
  have hd : B * D.data.K (A.x i) * dist (D.chart (A.x i) 0) ((f).symm^[n] y) ≤
      B * D.data.K z * R * Real.exp (-(t - ε) * n) := by
    rw [D.chart_zero]
    have hz : (A.x i : M) = (f).symm^[n] z := A.past_center n
    rw [hz]
    have hk := A.past_frame n
    rw [A.past_center] at hk
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hk hB.le) (hy n le_rfl)
      dist_nonneg (by positivity)).trans_eq ?_
    rw [show -(t - ε) * (n : ℝ) = ε * n + -t * n by ring, Real.exp_add]
    ring
  have hsmall : B * D.data.K z * R * Real.exp (-(t - ε) * n) < ρ (A.x i) := by
    refine lt_of_lt_of_le ?_ (A.past_radius hρ n)
    rw [mul_comm _ (ρ z)]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hR (Real.exp_pos _))
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (by linarith : -(t - ε) ≤ -η) (Nat.cast_nonneg _)))
        (le_trans (by positivity) hR.le))
  have hdom : ball 0 (ρ (A.x i)) ⊆ (D.chart (A.x i)).source :=
    ball_subset_closedBall.trans (A.dom i)
  have hinv (q : Coord du ds) (hq : q ∈ ball 0 (ρ (A.x i))) :
      (B * D.data.K (A.x i))⁻¹ * dist q 0 ≤
        dist (D.chart (A.x i) q) (D.chart (A.x i) 0) := by
    rw [dist_zero_right, dist_comm, inv_mul_le_iff₀ hK]
    exact (A.radial i q (ball_subset_closedBall hq)).2
  have hmem : (f).symm^[n] y ∈ ball (D.chart (A.x i) 0)
      ((B * D.data.K (A.x i))⁻¹ * ρ (A.x i)) := by
    rw [mem_ball, dist_comm, lt_inv_mul_iff₀ hK]
    exact hd.trans_lt hsmall
  obtain ⟨p, hp, hp'⟩ := RenormalisationCLT.Manifold.ball_subset_image_of_le_dist
    (I := I) (D.chart (A.x i)) (inv_pos.mpr hK) hdom hinv hmem
  refine ⟨p, hp, hp', ?_⟩
  rw [← hp'] at hd
  exact (A.radial i p (ball_subset_closedBall hp)).2.trans hd

include hM in
/-- Tracking through depth n only requires a tube bound up through n. -/
theorem past_of_dist_window (hB : 0 < B) (hρ : ∀ x, ρ (T x) ≤ Real.exp η * ρ x)
    (ht : η + ε ≤ t) (hR : B * D.data.K z * R < ρ z)
    (n : ℕ) (hy : ∀ i ≤ n, dist ((f).symm^[i] z) ((f).symm^[i] y) ≤ R * Real.exp (-t * i)) :
    let q := S.past ((D.chart z).symm y) n
    q ∈ ball 0 (ρ (A.x (-(n : ℤ)))) ∧
      D.chart (A.x (-(n : ℤ))) q = (f).symm^[n] y ∧
      ‖q‖ ≤ B * D.data.K z * R * Real.exp (-(t - ε) * n) := by
  dsimp only
  induction n with
  | zero =>
    obtain ⟨p, hp, heq, hd⟩ := A.chart_point hB hρ ht hR 0 hy
    have hs := A.dom _ (ball_subset_closedBall hp)
    have he := (D.chart _).left_inv hs
    rw [heq] at he
    simp only [Nat.cast_zero, neg_zero, Function.iterate_zero_apply, A.center] at he
    rw [GapSequence.past, he]
    exact ⟨hp, heq, hd⟩
  | succ n ih =>
    specialize ih (fun i hi => hy i (Nat.le_succ_of_le hi))
    obtain ⟨p, hp, heq, hd⟩ := A.chart_point hB hρ ht hR (n+1) hy
    obtain ⟨hdom, hstep⟩ := A.step _ p (ball_subset_closedBall hp)
    rw [show -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) by omega] at hdom hstep
    rw [heq, Function.iterate_succ_apply'] at hstep
    have he := (D.chart _).injOn hdom (A.dom _ (ball_subset_closedBall ih.1))
      ((hstep.symm.trans (T.apply_symm_apply _)).trans ih.2.1.symm)
    rw [GapSequence.past, ← he, Homeomorph.symm_apply_apply]
    exact ⟨hp, heq, hd⟩

include hM in
/-- All backward coordinates of a genuine tube point remain in the
balls of agreement. No arbitrary choice of an inverse branch enters. -/
theorem past_of_tube (hB : 0 < B) (hρ : ∀ x, ρ (T x) ≤ Real.exp η * ρ x)
    (ht : η + ε ≤ t) (hR : B * D.data.K z * R < ρ z)
    (hy : y ∈ Tube f t R z) (n : ℕ) :
    let q := S.past ((D.chart z).symm y) n
    q ∈ ball 0 (ρ (A.x (-(n : ℤ)))) ∧
      D.chart (A.x (-(n : ℤ))) q = (f).symm^[n] y ∧
      ‖q‖ ≤ B * D.data.K z * R * Real.exp (-(t - ε) * n) :=
  A.past_of_dist_window hB hρ ht hR n (fun i _ => hy i)

include A hM in
/-- Two points of one tube track each other in the extended sequence
over every finite backward interval. The leading constant is uniform
on blocks where the frame comparison is bounded. -/
theorem tracks (hB : 0 < B) (hρ : ∀ x, ρ (T x) ≤ Real.exp η * ρ x)
    (ht : η + ε ≤ t) (hR : B * D.data.K z * R < ρ z)
    (hy : y ∈ Tube f t R z) (hw : w ∈ Tube f t R z) (n : ℕ) :
    S.Tracks (t - ε) (2 * (B * D.data.K z * R)) n
      ((D.chart z).symm y) ((D.chart z).symm w) := by
  intro i _
  have h₁ := (A.past_of_tube hB hρ ht hR hy i).2.2
  have h₂ := (A.past_of_tube hB hρ ht hR hw i).2.2
  refine (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
  ring

end SmoothDynamics.Pesin.GapLinearData.Realizes
