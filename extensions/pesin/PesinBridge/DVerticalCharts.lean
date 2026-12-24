import PesinBridge.DVerticalGrowth
import PesinBridge.DProjectiveIntrinsic

/-!
# Local projective coordinates for the vertical derivative

A single orbit of fiber charts suffices. The conjugacy is required only
as an equality of germs at each step. Its differential gives the
derivative of the actual ambient iterate on vertical vectors.
-/

open Filter Topology Bundle Manifold
open scoped ContDiff Manifold
open SmoothDynamics.Frame SmoothDynamics.GrowthTransport
open InvariantGraphs.ExampleVertical InvariantGraphs.ExampleProjective

namespace InvariantGraphs.CenterProjective

noncomputable section

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "R(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {A : ℕ → W ≃L[ℝ] W} {e : ℕ → H ≃L[ℝ] W} {fac : ℕ → Fin 3 → ℝ}
    {d k : ℕ} {N M : Type}
    [MetricSpace N] [ChartedSpace E(d) N] [RiemannianBundle R(d,N)]
    [MetricSpace M] [ChartedSpace E(k) M] {F : N ≃ N} {proj : N → M}
    {ψ : ℕ → V → N} {s c a : ℝ}

def fiberDerivative (d : ℕ) {N : Type} [MetricSpace N] [ChartedSpace E(d) N]
    (g : V → N) : V →L[ℝ] TangentSpace I(d) (g 0) :=
  (mfderiv 𝓘(ℝ, V) I(d) g 0).comp
    (NormedSpace.fromTangentSpace (0 : V)).symm.toContinuousLinearMap

/-- The chart differential identifies the initial slope plane with the
vertical kernel. Its norm distortion along the orbit is subexponential. -/
structure FiberCharts (d k : ℕ) {N M : Type}
    [MetricSpace N] [ChartedSpace E(d) N] [RiemannianBundle R(d,N)]
    [MetricSpace M] [ChartedSpace E(k) M] (F : N ≃ N) (proj : N → M)
    (A : ℕ → W ≃L[ℝ] W) (e : ℕ → H ≃L[ℝ] W) (ψ : ℕ → V → N) : Prop where
  diff : ∀ n, MDifferentiableAt 𝓘(ℝ, V) I(d) (ψ n) 0
  vertical : ∀ v : TangentSpace I(d) (ψ 0 0),
    mfderiv I(d) I(k) proj (ψ 0 0) v = 0 ↔ ∃ w : V, fiberDerivative d (ψ 0) w = v
  step : ∀ n, ∀ᶠ v in 𝓝 (0 : V), F (ψ n v) =
    ψ (n+1) (slopes (e (n+1)) (act (A n) (line (e n) v)))
  distortion : ∃ K : ℕ → ℝ, HasRate K 0 ∧ ∀ n, 0 < K n ∧
    ∀ w : V, ‖w‖ / K n ≤ ‖fiberDerivative d (ψ n) w‖ ∧
      ‖fiberDerivative d (ψ n) w‖ ≤ K n * ‖w‖

theorem InvariantFrame.induced_succ (h : InvariantFrame A e fac) (n : ℕ) (v : V) :
    slopes (e (n+1)) (act (A n) (line (e n) (induced fac n v))) = induced fac (n+1) v := by
  rw [← h.projective_line]
  change inChart A e (n+1) v = _
  rw [h.chart_eq]

theorem InvariantFrame.germ_iterate (h : InvariantFrame A e fac)
    (hg : FiberCharts d k F proj A e ψ) (n : ℕ) :
    F^[n] ∘ ψ 0 =ᶠ[𝓝 0] ψ n ∘ induced fac n := by
  induction n with
  | zero =>
    refine Eventually.of_forall fun v => ?_
    have hi : induced fac 0 v = v := by
      rw [← h.chart_eq, inChart, projective, id_eq, slopes_line]
    simp [hi]
  | succ n ih =>
    have ht : Tendsto (induced fac n) (𝓝 0) (𝓝 0) := by
      simpa only [map_zero] using (induced fac n).continuous.tendsto 0
    filter_upwards [ih, ht.eventually (hg.step n)] with v hv hv'
    simp only [Function.comp_apply, Function.iterate_succ_apply'] at hv ⊢
    rw [hv, hv', h.induced_succ]

private theorem norm_deriv_germ {f g : V → N} (h : f =ᶠ[𝓝 0] g) (w : V) :
    ‖fiberDerivative d f w‖ = ‖fiberDerivative d g w‖ := by
  have hc (x y : N) (hy : x = y) (v : TangentSpace I(d) x) :
      ‖tangentSpaceCast I(d) x y v‖ = ‖v‖ := by subst y; rfl
  unfold fiberDerivative
  rw [h.mfderiv_eq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  exact hc _ _ h.eq_of_nhds.symm _

private theorem norm_deriv_linear {g : V → N} (hg : MDifferentiableAt 𝓘(ℝ, V) I(d) g 0)
    (L : V →L[ℝ] V) (w : V) :
    ‖fiberDerivative d (g ∘ L) w‖ = ‖fiberDerivative d g (L w)‖ := by
  have hc (p : V) (hp : p = 0) :
      ‖mfderiv 𝓘(ℝ, V) I(d) g p ((NormedSpace.fromTangentSpace p).symm (L w))‖ =
        ‖fiberDerivative d g (L w)‖ := by subst p; rfl
  unfold fiberDerivative
  rw [mfderiv_comp_of_eq hg L.mdifferentiableAt (map_zero L), mfderiv_eq_fderiv, L.fderiv]
  exact hc _ (map_zero L)

theorem InvariantFrame.vertical_norm (h : InvariantFrame A e fac)
    (hg : FiberCharts d k F proj A e ψ) (hF : ContMDiff I(d) I(d) 1 F) (n : ℕ) (w : V) :
    tangentNorm d F (ψ 0 0) (fiberDerivative d (ψ 0) w) n =
      ‖fiberDerivative d (ψ n) (induced fac n w)‖ := by
  rw [← norm_deriv_linear (hg.diff n), ← norm_deriv_germ (h.germ_iterate hg n)]
  unfold fiberDerivative tangentNorm
  rw [mfderiv_comp 0 ((hF.iterate n).mdifferentiable one_ne_zero _) (hg.diff 0)]
  rfl

theorem InvariantFrame.vertical_vector_rate (h : InvariantFrame A e fac)
    (hg : FiberCharts d k F proj A e ψ) (hF : ContMDiff I(d) I(d) 1 F)
    (hs : LineRate A e 0 s) (hc : LineRate A e 1 c) (hu : LineRate A e 2 a)
    (hsa : s < a) (w : V) (hw : w ≠ 0) :
    HasRate (tangentNorm d F (ψ 0 0) (fiberDerivative d (ψ 0) w))
      (if w.2 = 0 then s-c else a-c) := by
  obtain ⟨K, hK, hb⟩ := hg.distortion
  refine rate_of_sandwich (h.vector_rate hs hc hu hsa w hw) hK ?_ ?_
  · refine Eventually.of_forall fun n => ?_
    rw [h.vertical_norm hg hF, h.derivative]
    exact ((hb n).2 _).1
  · refine Eventually.of_forall fun n => ?_
    rw [h.vertical_norm hg hF, h.derivative]
    exact ((hb n).2 _).2

/-- In ambient manifold notation, the full restricted spectrum is the pair
of differences of the line exponents. -/
theorem InvariantFrame.vertical_rates (h : InvariantFrame A e fac)
    (hg : FiberCharts d k F proj A e ψ) (hF : ContMDiff I(d) I(d) 1 F)
    (hs : LineRate A e 0 s) (hc : LineRate A e 1 c) (hu : LineRate A e 2 a)
    (hsa : s < a) {z : N} (hz : ψ 0 0 = z) :
    verticalRates d k F proj z = {s-c, a-c} := by
  subst z
  rw [← spectrum_of_cases (h.vertical_vector_rate hg hF hs hc hu hsa)]
  apply Set.Subset.antisymm
  · rintro γ ⟨v, hv, hn, hr⟩
    obtain ⟨w, rfl⟩ := (hg.vertical v).mp hv
    exact ⟨w, fun hw => hn (by rw [hw, map_zero]), hr⟩
  · rintro γ ⟨w, hw, hr⟩
    refine ⟨_, (hg.vertical _).mpr ⟨w,rfl⟩, ?_, hr⟩
    obtain ⟨K, _, hb⟩ := hg.distortion
    exact norm_pos_iff.mp ((div_pos (norm_pos_iff.mpr hw) (hb 0).1).trans_le ((hb 0).2 w).1)

/-- This is the operator growth hypothesis in
`verticalWindowBound_of_C1_growth`. -/
theorem InvariantFrame.vertical_growth (h : InvariantFrame A e fac)
    (hg : FiberCharts d k F proj A e ψ) (hF : ContMDiff I(d) I(d) 1 F)
    (hs : LineRate A e 0 s) (hc : LineRate A e 1 c) (hu : LineRate A e 2 a)
    (hsa : s < a) {z : N} (hz : ψ 0 0 = z) :
    VerticalGrowth d k F proj z (a-c) := by
  subst z
  apply VerticalGrowth.of_individual
  intro v hv hn
  obtain ⟨w, rfl⟩ := (hg.vertical v).mp hv
  have hw : w ≠ 0 := fun hw => hn (by rw [hw, map_zero])
  refine ⟨_, ?_, h.vertical_vector_rate hg hF hs hc hu hsa w hw⟩
  split
  · exact sub_le_sub_right hsa.le _
  · exact le_rfl

end

end InvariantGraphs.CenterProjective
