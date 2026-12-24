import PesinBridge.CGapsPast
import PesinBridge.SequenceWindow

/-!
# A lower bound on separation in the ambient metric

A point of first contact with the coordinate window lies inside every
ball of agreement up to the contact time. At contact the radial estimate
in the reverse direction gives a lower bound for actual distance.
-/

open Filter Set Metric Bundle MeasureTheory InvariantGraphs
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
  (A : D.Realizes B ρ z S) {η t c s : ℝ}

local notation "f" => T.toHomeomorph.toEquiv

include A in
/-- A scaled lower bound in coordinates gives the same lower bound in
the manifold, up to the tempered frame distortion. -/
theorem contact_lower (hB : 0 < B) (hρ : ∀ x, ρ (T x) ≤ Real.exp η * ρ x)
    (ht : η ≤ t) {y : M} (hy : y ∈ (D.chart z).target) {n : ℕ}
    (hp : ∀ i ≤ n, ‖S.past ((D.chart z).symm y) i‖ ≤ ρ z * Real.exp (-t * i))
    (heq : ‖S.past ((D.chart z).symm y) n‖ = ρ z * Real.exp (-t * n)) :
    ρ z * Real.exp (-(t + ε) * n) ≤
      B * D.data.K z * dist ((f).symm^[n] z) ((f).symm^[n] y) := by
  have h := A.dist_window_of_past hB hρ ht le_rfl hy hp n le_rfl
  have hd := (A.radial _ _ h.1).2
  rw [D.chart_zero, A.past_center, h.2.1, heq] at hd
  rw [show -(t + ε) * (n : ℝ) = -t * n - ε * n by ring, Real.exp_sub, ← mul_div_assoc,
    div_le_iff₀ (Real.exp_pos _)]
  have hk := A.past_frame n
  rw [A.past_center] at hk
  refine hd.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hk hB.le) dist_nonneg).trans_eq ?_)
  ring

set_option maxHeartbeats 1000000 in
include A in
/-- A small connected set that does not satisfy any uniform backward
tube bound at rate s has large discrepancies at every sufficiently
large depth. The point witnessing the discrepancy may vary with depth. -/
theorem local_separation (hB : 0 < B) (hr : 0 < ρ z)
    (hρ : ∀ x, ρ (T x) ≤ Real.exp η * ρ x) (ht : η ≤ t)
    (hlo : Real.exp (σ + ε) + δ ≤ Real.exp t) (hhi : Real.exp t ≤ Real.exp (a - ε) - δ)
    (hst : s ≤ t - ε) (htc : t + ε < c) :
    ∃ r > (0 : ℝ), ∀ V : Set M, IsPreconnected V → (z : M) ∈ V → V ⊆ ball z.val r →
      (¬ ∃ R > (0 : ℝ), V ⊆ Tube f s R z) →
      ∀ᶠ n : ℕ in atTop, ∃ y ∈ V, Real.exp (-c * n) ≤
        dist ((f).symm^[n] z) ((f).symm^[n] y) := by
  have h0 : 0 ∈ (D.chart z).source := by
    have h := A.dom 0
    rw [A.center] at h
    exact h (mem_closedBall_self hr.le)
  have hz := (D.chart z).map_source h0
  have hzero := (D.chart z).left_inv h0
  rw [D.chart_zero] at hz hzero
  obtain ⟨r, hr', hs⟩ := Metric.isOpen_iff.mp
    ((D.chart z).isOpen_inter_preimage_symm (isOpen_ball (x := (0 : Coord du ds)) (ε := ρ z)))
    (z : M) ⟨hz, show (D.chart z).symm z ∈ ball 0 (ρ z) by rw [hzero]; exact mem_ball_self hr⟩
  refine ⟨r, hr', ?_⟩
  intro V hc hV hsub hfail
  have hm (y) (hy : y ∈ V) := hs (hsub hy)
  let W := (D.chart z).symm '' V
  have hW : IsPreconnected W :=
    hc.image _ ((D.chart z).continuousOn_symm.mono fun y hy => (hm y hy).1)
  have horigin : 0 ∈ W := ⟨z, hV, hzero⟩
  have hnorm : ∀ p ∈ W, ‖p‖ ≤ ρ z := by
    rintro _ ⟨y, hy, rfl⟩
    exact (mem_ball_zero_iff.mp (hm y hy).2).le
  have hK := zero_lt_one.trans_le (D.data.one_le_K z)
  have hout : ∃ p ∈ W, ∃ i : ℕ, ρ z * Real.exp (-t * i) < ‖S.past p i‖ := by
    by_contra! h
    apply hfail
    refine ⟨B * D.data.K z * ρ z, by positivity, ?_⟩
    intro y hy i
    have hb := A.dist_window_of_past hB hρ ht le_rfl (hm y hy).1
      (n := i) (fun j _ => h _ (mem_image_of_mem _ hy) j) i le_rfl
    rw [dist_comm] at hb
    exact hb.2.2.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hst) (Nat.cast_nonneg _)))
      (by positivity))
  have hlim := Real.tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr htc))
  filter_upwards [S.eventual_past_boundary hlo hhi hW horigin hnorm hout,
    hlim.eventually (eventually_ge_atTop (B * D.data.K z / ρ z))] with n hn hbound
  obtain ⟨_, ⟨y, hy, rfl⟩, hp, heq⟩ := hn
  refine ⟨y, hy, (mul_le_mul_iff_right₀ (mul_pos hB hK)).mp ?_⟩
  refine le_trans ?_ (A.contact_lower hB hρ ht (hm y hy).1 hp heq)
  refine (mul_le_mul_of_nonneg_right ((div_le_iff₀ hr).mp hbound) (Real.exp_pos _).le).trans_eq ?_
  simp only [Function.comp_apply]
  rw [mul_comm _ (ρ z), mul_assoc, ← Real.exp_add]
  congr 2
  ring

end SmoothDynamics.Pesin.GapLinearData.Realizes
