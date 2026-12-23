import PesinBridge.ReturnChart
import PesinBridge.SequenceWindow
import PesinBridge.ChartPairs

/-!
# Realization of the finite return chart

The constants are chosen before the two endpoints. The anchor z can
approximate the desired center on just the given finite segment. Every
comparison neighbor in the extended model is then represented by a real
point in the same ambient chart.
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

/-- Affine comparison between the fixed ambient coordinates and a
chart with the same atlas index. -/
theorem read_chart (Q : E →L[ℝ] Coord du ds) {j : Fin C.N}
    (hj : C.pick z = j) {p : Coord du ds} (hp : p ∈ (D.chart z).source) :
    Q (D.coord z p) + Q (extChartAt I (C.centre j) z) =
      Q (extChartAt I (C.centre j) (D.chart z p)) := by
  subst j
  rw [← map_add, chart, affineChart_apply,
    (extChartAt I _).right_inv (mem_affineChart_source I |>.mp hp)]

/-- One scale suffices both for real points and for neighbors supplied
by the inverse graph transform. -/
theorem exists_scale {B U L r h : ℝ} (hB : 0 < B) (hU : 0 < U)
    (hL : 0 < L) (hr : 0 < r) (hh : 0 < h) :
    ∃ R > (0 : ℝ), B * U * (R + R) + R ≤ min h r ∧ L * (B * U * (R + R) + R) ≤ h := by
  let v := 2 * B * U + 1
  have hv : 0 < v := by dsimp [v]; positivity
  let R := min (min h r) (h / L) / v
  have he : B * U * (R + R) + R = min (min h r) (h / L) := by
    rw [show B * U * (R + R) + R = R * v by dsimp [v]; ring]
    exact div_mul_cancel₀ _ hv.ne'
  refine ⟨R, by dsimp [R]; positivity, ?_, ?_⟩
  · rw [he]; exact min_le_left _ _
  · rw [he, mul_comm]
    exact (le_div_iff₀ hL).mp (min_le_right _ _)

variable [hM : IsRiemannianManifold I M]

include hM in
/-- Every point close to x lifts along z. Even after adding an error
of size R exp(-t i), the lifted segment remains in both chart domains. -/
theorem lift_window (hB : 0 < B) (hR : 0 < R) (hε : 0 < ε)
    (hη : 0 ≤ η) (ht : η + ε ≤ t) (hρ : ∀ w, ρ (T w) ≤ Real.exp η * ρ w)
    (hK : D.data.K z ≤ U) (hz : h ≤ ρ z) (hsmall : B * U * (R + R) + R ≤ min h r)
    (hx : OrbitWindow f t R n x z) (hy : OrbitWindow f t R n x y) :
    y ∈ (D.chart z).target ∧ ∀ i ≤ n,
      let p := S.past ((D.chart z).symm y) i
      D.chart (A.x (-(i : ℤ))) p = (f).symm^[i] y ∧
      ‖p‖ + R * Real.exp (-t * i) ≤ min (ρ (A.x (-(i : ℤ)))) r ∧
      ‖p‖ ≤ B * U * (R + R) * Real.exp (-(t - ε) * i) := by
  have hU : 0 < U := zero_lt_one.trans_le ((D.data.one_le_K z).trans hK)
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK hB.le)
    (add_nonneg hR.le hR.le)
  have hc : B * D.data.K z * (R + R) < ρ z :=
    hm.trans_lt ((lt_add_of_pos_right _ hR).trans_le
      (hsmall.trans ((min_le_left _ _).trans hz)))
  obtain ⟨hmem, hw⟩ := A.past_window_of_dist hB hρ ht hc (hy.symm.trans hx)
  refine ⟨hmem, ?_⟩
  intro i hi
  obtain ⟨_, he, hb⟩ := hw i hi
  have hb' := hb.trans (mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le)
  refine ⟨he, ?_, hb'⟩
  have he₁ : Real.exp (-t * (i : ℝ)) ≤ Real.exp (-(t - ε) * i) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  have he₂ : Real.exp (-(t - ε) * (i : ℝ)) ≤ Real.exp (-η * i) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  refine (add_le_add hb' (mul_le_mul_of_nonneg_left he₁ hR.le)).trans ?_
  rw [← add_mul]
  have hpos : 0 ≤ B * U * (R + R) + R := by positivity
  refine le_min ?_ ?_
  · refine le_trans ?_ (A.past_radius hρ i)
    rw [mul_comm _ (ρ z)]
    exact mul_le_mul (hsmall.trans ((min_le_left _ _).trans hz)) he₂ (Real.exp_pos _).le
      (hpos.trans (hsmall.trans ((min_le_left _ _).trans hz)))
  · refine (mul_le_of_le_one_right hpos (he₂.trans ?_)).trans (hsmall.trans (min_le_right _ _))
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hη)
      (Nat.cast_nonneg _))

end SmoothDynamics.Pesin.GapLinearData.Realizes
