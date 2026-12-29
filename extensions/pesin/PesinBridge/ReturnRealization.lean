import PesinBridge.FiniteLift

/-!
# Real return charts with uniform two-point bounds

At each time the chart comparison from coordinates to the manifold
has a fixed Lipschitz bound. The opposite comparison uses the tempered
frame constant. For a point on a plaque the faster rate absorbs this
loss, and for comparisons on the terminal level a return bounds it.
-/

open Set Metric Bundle MeasureTheory InvariantGraphs
open scoped ContDiff Manifold
open RenormalisationCLT.Pesin RenormalisationCLT.Pesin.Maldonado
open RenormalisationCLT.PesinUnstable.Charts

namespace SmoothDynamics.Pesin.GapLinearData.Realizes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]
  {T : M ≃ₘ^1⟮I, I⟯ M} {μ : Measure M} {d du ds : ℕ} {σ a ε : ℝ}
  {C : CollaredTangentAtlas I μ} {J : E ≃L[ℝ] Eu d}
  {D : GapLinearData T.toHomeomorph.toMeasurableEquiv μ
    (C.coordinates.matrixDerivative J T) σ a ε du ds}
  {K δ B : ℝ} {ρ : M → ℝ} {z : D.data.reg}
  {S : GapSequence du ds (a - ε) (σ + ε) K δ}
  (A : D.Realizes B ρ z S) {η t R L U r h : ℝ} {x y : M} {n : ℕ}

local notation "f" => T.toHomeomorph.toEquiv


variable [IsRiemannianManifold I M]

set_option maxHeartbeats 1800000 in
include A in
/-- Realize both the plaque pairs and all their finite-time comparison
neighbors inside one fixed physical chart domain F. -/
theorem return_chart {j : Fin C.N} {F : Set M} {β : ℝ}
    (Q : E →L[ℝ] Coord du ds) (hj : C.pick z = j)
    (hQ : ‖Q.comp (D.coord z).toContinuousLinearMap - ContinuousLinearMap.id ℝ _‖ ≤ 1 / 4)
    (hβ : S.β = β) (hB : 0 < B) (hR : 0 < R) (hε : 0 < ε)
    (hη : 0 ≤ η) (ht : η + ε ≤ t) (hρ : ∀ w, ρ (T w) ≤ Real.exp η * ρ w)
    (hK : D.data.K z ≤ U) (hK' : D.data.K ((f).symm^[n] z) ≤ U)
    (hz : h ≤ ρ z) (hF : closedBall (z : M) h ⊆ F)
    (hsmall : B * U * (R + R) + R ≤ min h r)
    (hmargin : L * (B * U * (R + R) + R) ≤ h)
    (hx : OrbitWindow f t R n x z)
    (hL : 0 < L) (hpair : ∀ w : D.data.reg, ∀ p ∈ closedBall (0 : Coord du ds) r,
      ∀ q ∈ closedBall (0 : Coord du ds) r,
        dist (D.chart w p) (D.chart w q) ≤ L * ‖p - q‖ ∧
        ‖p - q‖ ≤ L * D.data.K w * dist (D.chart w p) (D.chart w q)) :
    Nonempty (ReturnChart f F (fun y => Q (extChartAt I (C.centre j) y))
      (a - ε) (σ + ε) K δ β t (t + ε) R (max 1 (max L (L * U))) n x) := by
  let P (y : M) := (D.chart z).symm y
  let L' := max 1 (max L (L * U))
  have hL' : L ≤ L' := (le_max_left _ _).trans (le_max_right _ _)
  have hLU : L * U ≤ L' := (le_max_right _ _).trans (le_max_right _ _)
  have h0 := OrbitWindow.refl (f) t n x hR.le
  have hw (y : M) (hy : OrbitWindow f t R n x y) :=
    A.lift_window hB hR hε hη ht hρ hK hz hsmall hx hy
  have hp (y : M) (hy : OrbitWindow f t R n x y) (i : ℕ) (hi : i ≤ n) :
      S.past (P y) i ∈ closedBall 0 r :=
    mem_closedBall_zero_iff.mpr ((le_add_of_nonneg_right
      (mul_nonneg hR.le (Real.exp_pos _).le)).trans
        (((hw y hy).2 i hi).2.1.trans (min_le_right _ _)))
  have pair (y u : M) (hy : OrbitWindow f t R n x y) (hu : OrbitWindow f t R n x u)
      (i : ℕ) (hi : i ≤ n) :
      dist ((f).symm^[i] y) ((f).symm^[i] u) ≤ L * ‖S.past (P y) i - S.past (P u) i‖ ∧
      ‖S.past (P y) i - S.past (P u) i‖ ≤
        L * D.data.K (A.x (-(i : ℤ))) * dist ((f).symm^[i] y) ((f).symm^[i] u) := by
    rw [← ((hw y hy).2 i hi).1, ← ((hw u hu).2 i hi).1]
    exact hpair _ _ (hp y hy i hi) _ (hp u hu i hi)
  refine ⟨⟨S, hβ, _, Q (extChartAt I (C.centre j) z), hQ, P, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro y hy
    have hmem := (hw y hy).1
    have he := read_chart (D := D) Q hj ((D.chart z).map_target hmem)
    rw [(D.chart z).right_inv hmem] at he
    exact he
  · intro y hy i hi
    exact (pair _ _ h0 hy i hi).1.trans (mul_le_mul_of_nonneg_right hL' (norm_nonneg _))
  · intro y hy
    have hd := (pair _ _ h0 hy n le_rfl).2
    rw [A.past_center] at hd
    exact hd.trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hK' hL.le).trans hLU) dist_nonneg)
  · intro y u hy hu H' hH htu i hi
    have hd := (pair _ _ hu hy i hi).2
    have hframe := (A.past_frame i).trans (mul_le_mul_of_nonneg_left hK (Real.exp_pos _).le)
    have hU : 0 < U := zero_lt_one.trans_le ((D.data.one_le_K z).trans hK)
    rw [dist_comm] at hd
    refine hd.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hframe hL.le)
      (htu i) dist_nonneg (by positivity)).trans ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hLU hH) (Real.exp_pos _).le)
    rw [show -(t + ε) * (i : ℝ) = -(ε * i) + -t * i by ring, Real.exp_add,
      Real.exp_neg]
    field_simp
    exact le_rfl
  · intro y hy G hG q hq
    have had (i : ℕ) (hi : i ≤ n) :
        ‖S.past q i‖ ≤ min (ρ (A.x (-(i : ℤ)))) r := by
      have hq' := (hq i hi).trans (mul_le_mul_of_nonneg_right hG.2 (Real.exp_pos _).le)
      rw [norm_sub_rev] at hq'
      refine (norm_le_norm_sub_add (S.past q i) (S.past (P y) i)).trans ?_
      rw [norm_sub_rev, add_comm]
      exact (add_le_add le_rfl hq').trans (((hw y hy).2 i hi).2.1)
    have hdom (i : ℕ) (hi : i ≤ n) :
        S.past q i ∈ closedBall 0 (ρ (A.x (-(i : ℤ)))) :=
      mem_closedBall_zero_iff.mpr ((had i hi).trans (min_le_left _ _))
    have hrq (i : ℕ) (hi : i ≤ n) : S.past q i ∈ closedBall 0 r :=
      mem_closedBall_zero_iff.mpr ((had i hi).trans (min_le_right _ _))
    have hzero : q ∈ (D.chart z).source := by
      simpa only [Nat.cast_zero, neg_zero, A.center, GapSequence.past] using
        A.dom _ (hdom 0 (Nat.zero_le n))
    refine ⟨D.chart z q, hF ?_, read_chart Q hj hzero, ?_⟩
    · have htq : ‖q - P y‖ ≤ R := by
        have hq' := hq 0 (Nat.zero_le n)
        simp only [GapSequence.past, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one] at hq'
        exact hq'.trans hG.2
      have hpy : ‖P y‖ ≤ B * U * (R + R) := by
        simpa only [P, GapSequence.past, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
          using ((hw y hy).2 0 (Nat.zero_le n)).2.2
      have hqr : q ∈ closedBall 0 r := hrq 0 (Nat.zero_le n)
      have hzr : 0 ≤ r := (norm_nonneg q).trans (mem_closedBall_zero_iff.mp hqr)
      have hd := (hpair z _ hqr 0 (mem_closedBall_self hzr)).1
      rw [D.chart_zero, sub_zero] at hd
      refine mem_closedBall.mpr (hd.trans ((mul_le_mul_of_nonneg_left ?_ hL.le).trans hmargin))
      exact (norm_le_norm_sub_add _ (P y)).trans ((add_le_add htq hpy).trans_eq (add_comm _ _))
    · intro i hi
      have hd := (hpair (A.x (-(i : ℤ))) _ (hp y hy i hi) _ (hrq i hi)).1
      rw [A.chart_past_eq (p := q) (fun j hj => hdom j (hj.trans hi)),
        norm_sub_rev] at hd
      rw [← ((hw y hy).2 i hi).1]
      refine hd.trans ?_
      rw [mul_assoc]
      exact mul_le_mul hL' (hq i hi) (norm_nonneg _) (hL.le.trans hL')

end SmoothDynamics.Pesin.GapLinearData.Realizes
