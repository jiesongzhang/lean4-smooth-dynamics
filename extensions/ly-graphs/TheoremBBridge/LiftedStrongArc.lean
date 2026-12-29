import TheoremBBridge.FlatDescent
import TheoremBBridge.ArcStrong

/-!
# Complete strong lines upstairs

Arclength is taken in the norm of the isometric frame. The statement
of descent only concerns the projected endpoints. A change of lift
need not preserve a chosen representative in the cover.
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



structure LiftedStrongArc (Q : SmoothFrame 3 M V) (B : V → M) (G : V → V)
    (L : ∀ x : M, Submodule ℝ (TangentSpace I(3) x)) where
  arc : V → ℝ → V
  cont : Continuous (fun p : V × ℝ => arc p.1 p.2)
  origin : ∀ x, arc x 0 = x
  smooth : ∀ x, ContDiff ℝ 1 (arc x)
  speed : ∀ x s, ‖deriv (arc x) s‖ = 1
  tangent : ∀ x s, Q.q (B (arc x s)) (deriv (arc x) s) ∈ L (B (arc x s))
  embedded : ∀ x, Function.Injective (arc x)
  desc : ∀ p q, B p = B q → ∀ s, B (arc p s) = B (arc q s)
  back : ∀ p s, ∃ t, |t| ≤ |s| ∧ G (arc p s) = arc (G p) t

end
end LedrappierYoung.Vertical
