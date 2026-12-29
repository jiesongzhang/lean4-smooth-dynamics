import TheoremBBridge.ArcContinue
import TheoremBBridge.ArcGerm

/-!
# Inverse containment by continuation

At every meeting of an arc with the image of another arc, the
parameter change has strictly contracting derivative. Continuation
on the compact parameter interval includes the endpoints.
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
open RenormalisationCLT.Pesin InvariantGraphs
open LedrappierYoung.StrongArc

variable {M V : Type} [MetricSpace M] [ChartedSpace E(3) M] [IsManifold I(3) ∞ M]
    [RiemannianBundle TX(3,M)] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {α : ℝ} {f : C1PlusHolderDiffeo I(3) M α}
    {C : ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}
    {Q : SmoothFrame 3 M V} {z : V →L[ℝ] ℝ}
    {U : ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}
    {arc : M → ℝ → M}



namespace IntegralArcs

variable (D : IntegralArcs arc U)

include Q in
theorem included (hU : InvariantTangentLine 3 f U) (hu : ∀ z, 1 < lineExpansion 3 f U z)
    (x : M) : f.toHomeomorph.symm '' (arc x '' Icc (-D.r) D.r) ⊆
      arc (f.toHomeomorph.symm x) '' Icc (-D.r) D.r := by
  let y := f.toHomeomorph.symm x
  have hc (z : M) : ContinuousOn (arc z) (Icc (-D.r) D.r) :=
    fun _ ht => (D.smooth _ _ (abs_le.mpr ht)).continuousAt.continuousWithinAt
  have h₀ : arc x 0 = (⇑f ∘ arc y) 0 := by
    rw [Function.comp_apply,D.origin,D.origin]
    exact (f.toHomeomorph.apply_symm_apply _).symm
  rintro _ ⟨_,⟨s,hs,rfl⟩,rfl⟩
  obtain ⟨t,ht,h⟩ := arc_continue D.hr (hc x) (f.toHomeomorph.continuous.comp_continuousOn (hc y))
    h₀ (D.inverse_germ (Q := Q) hU hu x y) s (abs_le.mpr hs)
  exact ⟨t,abs_le.mp (ht.trans (abs_le.mpr hs)), by
    rw [h,Function.comp_apply]
    exact (f.toHomeomorph.symm_apply_apply _).symm⟩

/-- Arc data defined entirely in terms of the distribution give the
one-step dynamical hypothesis on the same closed interval. -/
def strong (Q : SmoothFrame 3 M V) (D : IntegralArcs arc U)
    (hU : InvariantTangentLine 3 f U) (hu : ∀ z, 1 < lineExpansion 3 f U z) :
    StrongArcs 3 f arc U :=
  ⟨D.r,D.hr,D.origin,D.embedded,D.smooth,D.speed,D.tangent,D.included (Q := Q) hU hu⟩

end IntegralArcs
end
end LedrappierYoung.Vertical
