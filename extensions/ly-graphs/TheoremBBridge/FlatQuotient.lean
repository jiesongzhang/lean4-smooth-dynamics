import TheoremBBridge.VerticalFlat

/-!
# Small perturbations on a flat quotient

Fix the covering projection and the linear model once. An inverse
branch of the projection at the origin lifts the difference from the
model. The branch is evaluated on the compact base. The inverse lift
uses the very same displacement, composed with the inverse base map.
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
    [AddCommGroup M]

/-- Static data of a flat quotient in a prescribed isometric frame. -/
structure FlatQuotient (Q : SmoothFrame 3 M V) where
  proj : V →+ M
  regular : ContMDiff 𝓘(ℝ,V) I(3) 1 proj
  differential : ∀ p w, mfderiv 𝓘(ℝ,V) I(3) proj p w = Q.q (proj p) w
  at_zero : IsLocalDiffeomorphAt 𝓘(ℝ,V) I(3) 1 proj 0
  difference : ContMDiff (I(3).prod I(3)) I(3) 1 (fun p : M × M => p.1 - p.2)

namespace FlatQuotient

variable {Q : SmoothFrame 3 M V} (B : FlatQuotient Q) [CompactSpace M]

theorem small_difference :
    ∃ δ > (0:ℝ), ∀ x y : M, dist x y < δ → x - y ∈ B.at_zero.localInverse.source := by
  obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp B.at_zero.localInverse_open_source 0
    (by simpa using B.at_zero.localInverse_mem_source)
  have hu := CompactSpace.uniformContinuous_of_continuous B.difference.continuous
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuous_iff.mp hu ε hε
  refine ⟨δ,hδ,fun x y h => he ?_⟩
  have hp : dist (x,y) (y,y) < δ := by simpa [Prod.dist_eq, hδ] using h
  have hx : dist (x - y) (y - y) < ε := hd hp
  simpa [Metric.mem_ball] using hx

theorem displacement (g : M → M) (hg : ContMDiff I(3) I(3) 1 g) :
    ∃ δ > (0:ℝ), ∀ f : M → M, ContMDiff I(3) I(3) 1 f →
      (∀ x, dist (f x) (g x) < δ) →
      ∃ v : M → V, ContMDiff I(3) 𝓘(ℝ,V) 1 v ∧ ∀ x, B.proj (v x) = f x - g x := by
  obtain ⟨δ,hδ,hd⟩ := B.small_difference
  refine ⟨δ,hδ,?_⟩
  intro f hf h
  have hs (x : M) := hd _ _ (h x)
  let v (x : M) := B.at_zero.localInverse (f x - g x)
  refine ⟨v,?_,fun x => B.at_zero.localInverse_right_inv (hs x)⟩
  have hh : ContMDiff I(3) I(3) 1 (fun x => f x - g x) :=
    B.difference.comp (hf.prodMk hg)
  intro x
  exact (B.at_zero.contMDiffOn_localInverse.contMDiffAt
    (B.at_zero.localInverse_open_source.mem_nhds (hs x))).comp x (hh x)

end FlatQuotient
end
end LedrappierYoung.Vertical
