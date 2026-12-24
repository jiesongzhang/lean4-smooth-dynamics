import PesinBridge.PairCoordinates
import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityCollaredMetric
import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityMetricDistortion

/-!
# Riemannian norms in paired charts

A uniform Hölder bound for the relative change of the metric is
needed only when the two points use the same ordinary chart. On the
complement of this neighborhood the two uniform norm comparisons suffice.
-/

open Set Metric MeasureTheory Bundle Manifold Filter Topology
open scoped ContDiff Manifold
open RenormalisationCLT.Pesin RenormalisationCLT.Pesin.Maldonado
open RenormalisationCLT.Pesin.Maldonado.SRBDensityAux

noncomputable section

namespace InvariantGraphs.PairAtlas

local notation "I(" d ")" => 𝓘(ℝ, Eu d)
local notation "R(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

variable {k : ℕ} {M : Type} [MetricSpace M] [ChartedSpace (Eu k) M]
    [IsManifold I(k) ∞ M] [RiemannianBundle R(k,M)]
    [MeasurableSpace M] {μ : Measure M} {α : ℝ}
    {C : CollaredTangentAtlas I(k) μ} (A : PairAtlas C)

def N (x y : M) (v : Eu k) : ℝ :=
  let e := extChartAt I(k) (A.c x y)
  ‖plaqueTangentMap I(k) e.symm (e y) v‖

theorem N_nonneg (x y : M) (v : Eu k) : 0 ≤ A.N x y v := norm_nonneg _

/-- The norm of a plaque tangent vector can be computed by differentiating
the coordinate representation and applying the inverse chart metric. -/
theorem norm_tangent {d : ℕ} {P : Eu d → M} (hp : ContMDiff I(d) I(k) 1 P)
    (x : M) (u v : Eu d) :
    ‖plaqueTangentMap I(k) P u v‖ =
      A.N x (P u) (fderiv ℝ ((extChartAt I(k) (A.c x (P u))) ∘ P) u v) := by
  let c := A.c x (P u)
  let e := extChartAt I(k) c
  let F := trivializationAt (Eu k) (TangentSpace I(k)) c
  have hsrc : P u ∈ e.source := A.source x (P u)
  have hx : P u ∈ (chartAt (Eu k) c).source := by rwa [← extChartAt_source (I := I(k))]
  have hF : P u ∈ F.baseSet := by rwa [TangentBundle.trivializationAt_baseSet (I := I(k))]
  have he (w : Eu k) : plaqueTangentMap I(k) e.symm (e (P u)) w = F.symmL ℝ (P u) w := by
    unfold plaqueTangentMap
    rw [← mfderivWithin_univ, ← (I(k)).range_eq_univ, ← TangentBundle.symmL_trivializationAt hx]
    rfl
  have hc : ContMDiffAt I(k) I(k) 1 e (P u) :=
    contMDiffOn_extChartAt.contMDiffAt ((chartAt (Eu k) c).open_source.mem_nhds hx)
  have hh := mfderiv_comp u (hc.mdifferentiableAt one_ne_zero)
    ((hp u).mdifferentiableAt one_ne_zero)
  rw [mfderiv_eq_fderiv] at hh
  have hh' : fderiv ℝ (e ∘ P) u v = mfderiv I(k) I(k) e (P u)
      (plaqueTangentMap I(k) P u v) := DFunLike.congr_fun hh v
  change _ = ‖plaqueTangentMap I(k) e.symm (e (P u)) (fderiv ℝ (e ∘ P) u v)‖
  rw [he, e.left_inv hsrc, hh']
  have hd : mfderiv I(k) I(k) e (P u) = F.continuousLinearMapAt ℝ (P u) :=
    (TangentBundle.continuousLinearMapAt_trivializationAt hx).symm
  rw [hd]
  exact congrArg norm (F.symmL_continuousLinearMapAt (R := ℝ) hF (plaqueTangentMap I(k) P u v)).symm

variable [CompactSpace M] [IsContMDiffRiemannianBundle I(k) 1 (Eu k) R(k,M)]

theorem N_bounds (x y : M) (v : Eu k) :
    ‖v‖ ≤ C.coordinates.bound * A.N x y v ∧ A.N x y v ≤ C.coordinates.bound * ‖v‖ := by
  have h := C.inverseChart_tangent_bounds (A.idx x y) (mem_image_of_mem _ (A.mem x y)) v
  exact ⟨(inv_mul_le_iff₀ C.coordinates.bound_pos).mp h.1, h.2⟩

theorem N_sub (x y : M) (v w : Eu k) :
    A.N x y v ≤ A.N x y w + C.coordinates.bound * ‖v-w‖ := by
  have h := (A.N_bounds x y (v-w)).2
  unfold N at h ⊢
  simp only [map_sub] at h
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add h le_rfl).trans_eq (add_comm _ _))

theorem exists_metric_bound (hα : 0 < α) (hα' : α ≤ 1) :
    ∃ D ≥ (0 : ℝ), ∀ x y : M, ∀ v : Eu k,
      A.N x x v ≤ (1 + D * dist x y ^ α) * A.N x y v ∧
      A.N x y v ≤ (1 + D * dist x y ^ α) * A.N x x v := by
  obtain ⟨L, hL, h⟩ := C.exists_inverseChart_relative_norm
  let r := min A.r 1
  have hr : 0 < r := lt_min A.pos one_pos
  let B := C.coordinates.bound
  let D := max (L * A.L) (B * B / r ^ α)
  have hD : 0 ≤ D := (mul_nonneg hL A.lip).trans (le_max_left _ _)
  refine ⟨D, hD, ?_⟩
  intro x y v
  rcases lt_or_ge (dist x y) r with hxy | hxy
  · have hd := hxy.trans_le (min_le_left _ _)
    have he : dist x y ≤ dist x y ^ α := by
      rcases dist_nonneg (x := x) (y := y) |>.eq_or_lt with hzero | hpos
      · exact hzero.ge.trans (Real.rpow_nonneg dist_nonneg _)
      simpa using Real.rpow_le_rpow_of_exponent_ge hpos
        (hxy.le.trans (min_le_right _ _)) hα'
    have hy := A.mem x y
    rw [A.same x y hd] at hy
    let e := extChartAt I(k) (C.centre (A.idx x x))
    have h₁ := h (A.idx x x) _ (mem_image_of_mem _ (A.mem x x)) _ (mem_image_of_mem _ hy) v
    have h₂ := h (A.idx x x) _ (mem_image_of_mem _ hy) _ (mem_image_of_mem _ (A.mem x x)) v
    have hb : L * dist (e x) (e y) ≤ D * dist x y ^ α := by
      refine (mul_le_mul_of_nonneg_left (A.bound x y hd) hL).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul (le_max_left _ _) he dist_nonneg hD
    have hb' : L * dist (e y) (e x) ≤ D * dist x y ^ α := by rw [dist_comm]; exact hb
    unfold N c
    rw [A.same x y hd]
    exact ⟨h₁.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl hb) (norm_nonneg _)),
      h₂.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl hb') (norm_nonneg _))⟩
  · have hB : 0 ≤ B := C.coordinates.bound_pos.le
    have hm : B * B ≤ D * dist x y ^ α :=
      ((div_le_iff₀ (Real.rpow_pos_of_pos hr α)).mp (le_max_right _ _)).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr.le hxy hα.le) hD)
    have hg (w z : M) : A.N x w v ≤ (1 + D * dist x y ^ α) * A.N x z v := by
      refine (A.N_bounds x w v).2.trans ((mul_le_mul_of_nonneg_left
        (A.N_bounds x z v).1 hB).trans ?_)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hm.trans (le_add_of_nonneg_left one_pos.le))
        (A.N_nonneg _ _ _)
    exact ⟨hg _ _, hg _ _⟩

end InvariantGraphs.PairAtlas
