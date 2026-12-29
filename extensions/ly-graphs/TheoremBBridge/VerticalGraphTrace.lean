import TheoremBBridge.VerticalArcCone

/-!
# Deriving the strong traces

Fix a local Euclidean graph with the two required coordinates.
On a smaller square, every embedded strong arc that stays in the
graph automatically supplies a strong trace with common constants.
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

local notation "A" => 𝓘(ℝ, ℝ × ℝ)

namespace FlatLift


variable (L : FlatLift Q f z) {G : ℝ × ℝ → V} {u : V →L[ℝ] ℝ}

set_option maxHeartbeats 1500000 in
theorem graph_trace (D : StrongArcs 3 f arc U)
    {k r ρ H t y : ℝ} (hk : 0 < k) (hr : 0 < r) (hr' : r ≤ D.r)
    (hh : 2*ρ < k*(r/2)) (hH : k⁻¹ ≤ H) (hy : y ∈ Icc (-ρ) ρ)
    (hl : ∀ x w, ‖w‖ = 1 → Q.q x w ∈ U x → k ≤ |u w|)
    (ht : ∀ x w, Q.q x w ∈ U x → |z w| ≤ |u w| / 3)
    (hc : (z (G (t,y) - G 0),u (G (t,y) - G 0)) = (t,y))
    {γ : ℝ → V} (hγ : γ 0 = G (t,y))
    (he : ∀ s ∈ Ioo (-r) r, DifferentiableAt ℝ γ s ∧ L.proj (γ s) = arc (L.proj (G (t,y))) s ∧
        G (z (γ s - G 0),u (γ s - G 0)) = γ s) :
    Nonempty (StrongTrace arc (L.proj ∘ G) ρ H t y) := by
  have hi : Icc (-(r/2)) (r/2) ⊆ Ioo (-r) r := by
    rintro s ⟨ha,hb⟩
    constructor <;> linarith
  have hcone (s : ℝ) (hs : s ∈ Icc (-(r/2)) (r/2)) :=
    L.arc_cone D hl ht hr' (hi hs) (fun a ha => (he a ha).2.1) (he _ (hi hs)).1
  apply ArcInverse.strong (u := fun a => u (γ a - G 0)) (z := fun a => z (γ a - G 0))
    (v := fun a => u (deriv γ a)) (w := fun a => z (deriv γ a)) (half_pos hr) hk hh hH hy
  · rw [hγ]
    exact congrArg Prod.snd hc
  · rw [hγ]
    exact congrArg Prod.fst hc
  · intro s hs
    exact ⟨u.hasFDerivAt.comp_hasDerivAt s
      ((he s (hi hs)).1.hasDerivAt.sub_const _),(hcone _ hs).1⟩
  · intro s hs
    exact ⟨z.hasFDerivAt.comp_hasDerivAt s
      ((he s (hi hs)).1.hasDerivAt.sub_const _),(hcone _ hs).2⟩
  · intro s hs
    rw [Function.comp_apply,(he s (hi hs)).2.2]
    exact (he s (hi hs)).2.1

end FlatLift
end
end LedrappierYoung.Vertical
