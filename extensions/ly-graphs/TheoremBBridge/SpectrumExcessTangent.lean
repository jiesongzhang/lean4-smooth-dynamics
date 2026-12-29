import TheoremBBridge.SpectrumExcessMidpoint

/-!
# Estimating distance to the intrinsic neutral tangent space

One bounded coordinate change at the centre and one at each endpoint
suffice to pass from the matrix estimate to the Riemannian derivative.
We absorb these fixed constants by slightly decreasing the exponent.
-/

open MeasureTheory ErgodicTheory Manifold Bundle Set Filter
open SmoothDynamics.Frame SmoothDynamics.GrowthTransport
open scoped Topology Matrix.Norms.L2Operator

namespace LedrappierYoung.Excess

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))
local notation "TX(" d "," X ")" => (fun x : X => TangentSpace I(d) x)

variable {n : ℕ} {Y : Type} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
    [ChartedSpace V(n) Y] [IsManifold I(n) 1 Y] [RiemannianBundle TX(n,Y)]
    {ν : Measure Y} [IsProbabilityMeasure ν] {F : Y ≃ᵐ Y}
local notation "clm" => Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n)

omit [BorelSpace Y] [CompactSpace Y] in
private theorem endpoint (e : Choice n Y) {B : ℝ}
    (hb : ∀ x, ‖(e.e x).toContinuousLinearMap‖ ≤ B)
    (hF : ContMDiff I(n) I(n) 1 F) (x : Y) (v : TangentSpace I(n) x) (l : ℕ) :
    ‖clm (cocycle (gen e F) F l x) (e.e x v)‖ ≤ B * tangentNorm n F x v l := by
  have h : Function.Semiconj id F F := fun _ => rfl
  have hm : clm (cocycle (gen e F) F l x) = mat e e (F^[l]) x := cocycle_mat e hF h l x
  rw [hm, mat]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]
  exact (e.e _).toContinuousLinearMap.le_of_opNorm_le (hb _) _

omit [BorelSpace Y] [CompactSpace Y] in
private theorem both (e : Choice n Y) {B : ℝ} (hB : 0 < B)
    (hb : ∀ x, ‖(e.e x).toContinuousLinearMap‖ ≤ B)
    (hF : ContMDiff I(n) I(n) 1 F) (hFi : ContMDiff I(n) I(n) 1 F.symm)
    (x : Y) (v : TangentSpace I(n) x) (l : ℕ) :
    max ‖clm (cocycleZ (gen e F) F l x) (e.e x v)‖
      ‖clm (cocycleZ (gen e F) F (-l) x) (e.e x v)‖ ≤
    B * max (tangentNorm n F x v l) (tangentNorm n F.symm x v l) := by
  have he : backwardGen (gen e F) F = gen e F.symm := by
    funext y
    rw [backwardGen, inverse_matrix e hF hFi, F.apply_symm_apply]
  rw [cocycleZ_natCast, cocycleZ_neg, he]
  exact max_le ((endpoint e hb hF x v l).trans
    (mul_le_mul_of_nonneg_left (le_max_left _ _) hB.le))
    ((endpoint e hb hFi x v l).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hB.le))

/-- An arbitrary fixed multiplier can be absorbed into the exponential. -/
theorem absorb {B a : ℝ} (hB : 0 < B) (ha : 0 < a) :
    ∀ᶠ l in atTop, B * scale (-a) l ≤ scale (-(a/2)) l :=
  rate_le_scale ((hasRate_const hB).mul (scale_rate _)) (by linarith)

theorem tangent_midpoint [IsContinuousRiemannianBundle V(n) TX(n,Y)]
    (he : Ergodic F ν) (hF : ContMDiff I(n) I(n) 1 F) (hFi : ContMDiff I(n) I(n) 1 F.symm) :
    ∃ a > 0, ∀ᵐ x ∂ν, ∃ᶠ l : ℕ in atTop, ∀ W : Submodule ℝ (TangentSpace I(n) x),
      (∀ w, w ∈ W ↔ w = 0 ∨ HasRate (tangentNorm n F x w) 0 ∧
        HasRate (tangentNorm n F.symm x w) 0) →
      ∀ v, ∃ w ∈ W, ‖v - w‖ ≤ scale (-a) l *
        max (tangentNorm n F x v l) (tangentNorm n F.symm x v l) := by
  let e := SmoothDynamics.Frame.choose n Y
  obtain ⟨k,lam,E,rank,U,R⟩ := derivative_splitting e he hF hFi
  obtain ⟨B,hB,hb⟩ := e.bound
  obtain ⟨a,ha,h⟩ := midpoint R he.toMeasurePreserving
  refine ⟨a/2,by positivity,?_⟩
  filter_upwards [R.full,h] with x hx hx'
  have hr := R.tangent_rates hF hFi x hx
  refine (hx'.and_eventually (absorb (B := B*2*B) (by positivity) ha)).mono
    fun l hl W hW v => ?_
  obtain ⟨u,hu,hu'⟩ := hl.1 (e.e x v)
  have hs : (⨆ i ∈ neutral lam, E i x) ≤ W.comap (e.e x).symm.toLinearEquiv.toLinearMap := by
    refine iSup₂_le fun i hi z hz => ?_
    have ht : (e.e x).symm z ∈ tangentBand e x (E i x) := by
      rwa [mem_tangentBand,ContinuousLinearEquiv.apply_symm_apply]
    have htest := (hr.test i _).mp ht
    rw [(Finset.mem_filter.mp hi).2,neg_zero] at htest
    exact (hW _).mpr htest
  refine ⟨(e.e x).symm u,hs hu,?_⟩
  have hw := (e.e x).symm.toContinuousLinearMap.le_of_opNorm_le (hb x).2 (e.e x v - u)
  rw [ContinuousLinearEquiv.coe_coe, map_sub, ContinuousLinearEquiv.symm_apply_apply] at hw
  let D := max (tangentNorm n F x v l) (tangentNorm n F.symm x v l)
  have hd : 0 ≤ D := le_max_of_le_left (norm_nonneg _)
  refine hw.trans ((mul_le_mul_of_nonneg_left (hu'.trans (mul_le_mul_of_nonneg_left
    (both e hB (fun y => (hb y).1) hF hFi x v l)
    (mul_nonneg zero_le_two (scale_pos _ _).le))) hB.le).trans ?_)
  change B * (2 * scale (-a) l * (B * D)) ≤ _
  rw [show B * (2 * scale (-a) l * (B * D)) = B * 2 * B * scale (-a) l * D by ring]
  exact mul_le_mul_of_nonneg_right hl.2 hd

end LedrappierYoung.Excess
