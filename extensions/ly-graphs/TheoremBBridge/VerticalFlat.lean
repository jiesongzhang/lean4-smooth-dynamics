import TheoremBBridge.VerticalCoefficient

/-!
# The signed cocycle on an isometric Euclidean cover

A lift of the base diffeomorphism and a covering projection with the
prescribed differential give the true signed dynamics by the chain rule.
The upper bound on the change in one linear height is the only
quantitative assumption on the covering action.
-/

open MeasureTheory Manifold Bundle Filter Module Set
open SmoothDynamics.Frame SmoothDynamics.GrowthTransport
open scoped Topology Manifold

namespace LedrappierYoung.Vertical

noncomputable section

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "TX(" d "," N ")" => (fun z : N => TangentSpace I(d) z)


open scoped ContDiff MeasureTheory
open RenormalisationCLT.Pesin InvariantGraphs InvariantGraphs.CenterArc
open LedrappierYoung.StrongArc

variable {M V : Type} [MetricSpace M] [ChartedSpace E(3) M] [IsManifold I(3) ∞ M]
    [RiemannianBundle TX(3,M)] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {α : ℝ} {f : C1PlusHolderDiffeo I(3) M α}
    {C : ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}
    {Q : SmoothFrame 3 M V} {z : V →L[ℝ] ℝ}

/-- Local isometry coordinates of a Euclidean cover in a fixed frame. -/
structure FlatLift (Q : SmoothFrame 3 M V) (f : M → M) (z : V →L[ℝ] ℝ) where
  proj : V → M
  regular : ContMDiff 𝓘(ℝ,V) I(3) 1 proj
  differential : ∀ p w, mfderiv 𝓘(ℝ,V) I(3) proj p w = Q.q (proj p) w
  F : V → V
  smooth : ContDiff ℝ 1 F
  cover : Function.Semiconj proj F f
  D : ℝ
  displacement : ∀ p, |z (F p) - z p| ≤ D

namespace FlatLift

variable [FiniteDimensional ℝ V] (A : FlatLift Q f z)
    (hz : Transverse Q C z) (h : InvariantTangentLine 3 f C)

set_option maxHeartbeats 1000000 in
theorem derivative (p w : V) : fderiv ℝ A.F p w = Q.action f (A.proj p) w := by
  let G (g : V → M) := (Q.q (g p)).symm (mfderiv 𝓘(ℝ,V) I(3) g p w)
  have he : G (A.proj ∘ A.F) = G (⇑f ∘ A.proj) :=
    congrArg G (funext A.cover)
  have hp := A.regular.mdifferentiable one_ne_zero
  have hF : MDifferentiable 𝓘(ℝ,V) 𝓘(ℝ,V) A.F :=
    (contMDiff_iff_contDiff.mpr A.smooth).mdifferentiable one_ne_zero
  unfold G at he
  rw [mfderiv_comp p (hp _) (hF _), mfderiv_comp p (f.holder.1.mdifferentiable one_ne_zero _)
    (hp _)] at he
  change (Q.q (A.proj (A.F p))).symm (mfderiv 𝓘(ℝ,V) I(3) A.proj (A.F p)
      (mfderiv 𝓘(ℝ,V) 𝓘(ℝ,V) A.F p w)) =
    (Q.q (f (A.proj p))).symm (mfderiv I(3) I(3) f (A.proj p)
      (mfderiv 𝓘(ℝ,V) I(3) A.proj p w)) at he
  erw [A.differential, A.differential, LinearIsometryEquiv.symm_apply_apply,
    mfderiv_eq_fderiv] at he
  exact he

variable [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- The coefficient does not depend on the chosen preimage in the cover. -/
def centerLift : CenterLift f.toHomeomorph.toEquiv (lineExpansion 3 f C) V := by
  let hk := uniform_cone (z := z) (hz.continuous h)
    (fun x => (hz.unit_spec h x).2.2.ne')
  refine ⟨A.F,A.proj,hz.unit h,hz.coefficient h,?_,
    (hz.coefficient_continuous h).measurable,hz.abs_coefficient h,z,A.D,A.displacement,
    hk.choose,hk.choose_spec.1.le,hk.choose_spec.2⟩
  refine ⟨A.smooth,A.cover,fun x => (hz.unit_spec h x).1,?_,?_⟩
  · intro x
    exact abs_pos.mp ((h.expansion_pos (T := f.toHomeomorph.toEquiv)
      f.holder.1 f.holder_symm.1 x).trans_eq (hz.abs_coefficient h x).symm)
  intro p
  rw [A.derivative, hz.action h]
  rfl

theorem observation :
    (A.centerLift hz h).observation = Q.observation h :=
  funext fun x => (hz.observation h x).symm

end FlatLift

end
end LedrappierYoung.Vertical
