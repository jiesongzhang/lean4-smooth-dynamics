import TheoremBBridge.VerticalAffine
import RenormalisationCLT.Pesin.Defs.HigherRegularity
import RenormalisationCLT.Pesin.Unstable.LocalHolderCalculus

/-!
# Local Hölder regularity of the tangent lift

For a C² map with locally Hölder second derivative the tangent lift is
C¹ with the same local Hölder exponent. The estimate is local in both
the base and the vector variable.
-/

open MeasureTheory Manifold Bundle Filter Module Set
open SmoothDynamics.Frame SmoothDynamics.GrowthTransport
open scoped Topology Manifold

namespace LedrappierYoung.Vertical

noncomputable section

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "TX(" d "," N ")" => (fun z : N => TangentSpace I(d) z)

open RenormalisationCLT.PesinUnstable.Charts

section Normed

variable {V W Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {β : ℝ} {f : V → W} {g : W → Z} {x : V}

/-- C¹ with locally Hölder derivative at a point in normed coordinates. -/
structure HolderAt (f : V → W) (β : ℝ) (x : V) : Prop where
  regular : ContDiffAt ℝ 1 f x
  estimate : LocHolderAt (fderiv ℝ f) β x

theorem HolderAt.of_two (hf : ContDiffAt ℝ 2 f x) (hβ : β ≤ 1) :
    HolderAt f β x :=
  ⟨hf.of_le (by decide), .of_contDiffAt (hf.fderiv_right (by decide)) hβ⟩

theorem HolderAt.comp (hg : HolderAt g β (f x)) (hf : HolderAt f β x) (hβ : 0 ≤ β) :
    HolderAt (g ∘ f) β x :=
  ⟨hg.regular.comp x hf.regular,
    .fderiv_comp hβ hg.regular hf.regular hg.estimate hf.estimate⟩

theorem HolderAt.add {h : V → W} (hf : HolderAt f β x) (hh : HolderAt h β x) :
    HolderAt (f + h) β x := by
  refine ⟨hf.regular.add hh.regular, (hf.estimate.add hh.estimate).congr ?_⟩
  filter_upwards [hf.regular.eventually (by simp), hh.regular.eventually (by simp)]
    with y hy hy'
  exact (fderiv_add (hy.differentiableAt one_ne_zero) (hy'.differentiableAt one_ne_zero)).symm

theorem HolderAt.prod {h : V → Z} (hf : HolderAt f β x) (hh : HolderAt h β x)
    (hβ : 0 ≤ β) (hβ' : β ≤ 1) : HolderAt (fun y => (f y, h y)) β x := by
  let L := ContinuousLinearMap.inl ℝ W Z
  let R := ContinuousLinearMap.inr ℝ W Z
  have hl : HolderAt L β (f x) := .of_two L.contDiff.contDiffAt hβ'
  have hr : HolderAt R β (h x) := .of_two R.contDiff.contDiffAt hβ'
  have he : (fun y => (f y, h y)) = L ∘ f + R ∘ h := by
    ext y <;> simp [L, R]
  rw [he]
  exact (hl.comp hf hβ).add (hr.comp hh hβ)

/-- The usual coordinate expression of the tangent map. -/
def tangentLift (f : V → W) (p : V × V) : W × W := (f p.1, fderiv ℝ f p.1 p.2)

theorem holder_tangentLift (hf : ContDiffAt ℝ 2 f x)
    (hh : LocHolderAt (fderiv ℝ (fderiv ℝ f)) β x) (hβ : 0 ≤ β) (hβ' : β ≤ 1)
    (v : V) : HolderAt (tangentLift f) β (x,v) := by
  have ha : HolderAt (@Prod.fst V V) β (x,v) := .of_two contDiffAt_fst hβ'
  have hb : HolderAt (@Prod.snd V V) β (x,v) := .of_two contDiffAt_snd hβ'
  have hd : HolderAt (fderiv ℝ f) β x := ⟨hf.fderiv_right (by decide), hh⟩
  let ev := fun p : (V →L[ℝ] W) × V => p.1 p.2
  have he : ContDiff ℝ 2 ev := by unfold ev; fun_prop
  have h1 := (HolderAt.of_two hf hβ').comp ha hβ
  have h2 := (hd.comp ha hβ).prod hb hβ hβ'
  exact h1.prod ((HolderAt.of_two he.contDiffAt hβ').comp h2 hβ) hβ hβ'

theorem norm_second_sub_le (f : V → W) (x y : V) :
    ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y‖ ≤
      ‖iteratedFDeriv ℝ 2 f x - iteratedFDeriv ℝ 2 f y‖ := by
  let A := iteratedFDeriv ℝ 2 f x - iteratedFDeriv ℝ 2 f y
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    fun w => ?_
  have h := A.le_opNorm ![v,w]
  simpa [A, iteratedFDeriv_two_apply, Fin.prod_univ_two, mul_assoc] using h

end Normed

open RenormalisationCLT.Pesin
open scoped ContDiff

variable {M : Type} {k : ℕ} [MetricSpace M] [ChartedSpace E(k) M]
    [IsManifold I(k) ∞ M] {β : ℝ} {f : M → M}

/-- The manuscript's C^(2+β) assumption gives Hölder regularity of the
ordinary tangent lift in the preferred base charts. -/
theorem holder_tangent_chart (hf : IsContMDiffHolder I(k) I(k) 2 β f)
    (hβ : 0 < β) (hβ' : β ≤ 1) (x : M) (v : E(k)) :
    HolderAt (tangentLift ((chartAt E(k) (f x)) ∘ f ∘ (chartAt E(k) x).symm))
      β (chartAt E(k) x x, v) := by
  have hc : ContMDiff I(k) I(k) 2 f := by simpa using hf.1
  refine holder_tangentLift (chart_smooth hc _ _ _ (mem_chart_source _ _) (mem_chart_source _ _))
    ?_ hβ.le hβ' v
  obtain ⟨C, U, hU, h⟩ := hf.2 hβ x
  simp only [ModelWithCorners.range_eq_univ, nhdsWithin_univ, iteratedFDerivWithin_univ] at hU h
  refine ⟨max C 0, le_max_right _ _, U, hU, fun p hp q hq => ?_⟩
  refine (norm_second_sub_le (writtenInExtChartAt I(k) I(k) x f) p q).trans ?_
  exact (h _ hp _ hq).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (norm_nonneg _) _))

end
end LedrappierYoung.Vertical
