import TheoremBBridge.VerticalGraph

/-!
# Connectedness of the projective space over a connected base

The graph of a continuous line meets every fiber. Two distinct
projective lines are joined by projectivizing an affine line
that avoids zero, in any dimension.
-/

open MeasureTheory Manifold Bundle Filter Module Set
open SmoothDynamics.Frame SmoothDynamics.GrowthTransport
open scoped Topology Manifold

namespace LedrappierYoung.Vertical

noncomputable section

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "TX(" d "," N ")" => (fun z : N => TangentSpace I(d) z)

open scoped ContDiff
open RenormalisationCLT.Pesin

namespace ProjectiveBundle

variable {d k : ℕ} {N M : Type} [MetricSpace M] [ChartedSpace E(k) M]
    [IsManifold I(k) ∞ M] [RiemannianBundle TX(k,M)]
    [MetricSpace N] [ChartedSpace E(d) N]
    {J : ∀ x : M, TangentSpace I(k) x → N} {proj : N → M}
    {L : ∀ x : M, Submodule ℝ (TangentSpace I(k) x)}
    {f : M ≃ M} {F : N ≃ N}

private theorem join_in_fiber (P : ProjectiveBundle d k proj J)
    {x : M} {v w : TangentSpace I(k) x} (hv : v ≠ 0) (hw : w ≠ 0) :
    ∃ D : Set N, J x v ∈ D ∧ J x w ∈ D ∧ IsPreconnected D := by
  by_cases he : J x v = J x w
  · exact ⟨{J x w}, he, rfl, isPreconnected_singleton⟩
  let p := fun t : ℝ => t • v + (1 - t) • w
  have hn (t : ℝ) : p t ≠ 0 := by
    intro h
    by_cases h₀ : t = 0
    · exact hw (by simpa [p,h₀] using h)
    apply he
    refine (P.same_line hv hw).mpr ⟨t⁻¹ * (-(1-t)), ?_⟩
    have h' := eq_neg_of_add_eq_zero_left h
    rw [mul_smul, neg_smul, ← h', inv_smul_smul₀ h₀]
  have hp : Continuous p := by unfold p; fun_prop
  have hj : Continuous (fun t => J x (p t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hu := (P.smooth (⟨x,p t⟩ : TangentBundle I(k) M) (hn t)).continuousAt
    exact hu.comp (f := fun s => (⟨x,p s⟩ : TangentBundle I(k) M))
      (((FiberBundle.continuous_totalSpaceMk E(k) TX(k,M) x).comp hp).continuousAt)
  exact ⟨range (fun t => J x (p t)), ⟨1, by simp [p]⟩, ⟨0, by simp [p]⟩, isPreconnected_range hj⟩

theorem connected [ConnectedSpace M] (P : ProjectiveBundle d k proj J)
    (hL : InvariantTangentLine k f L) : ConnectedSpace N := by
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  let g := graph J hL
  have hg := isPreconnected_range (P.graph_continuous hL)
  refine connectedSpace_iff_univ.mpr ⟨⟨g x, mem_univ _⟩, isPreconnected_of_forall (g x) ?_⟩
  intro z _
  obtain ⟨w, hw, hw'⟩ := P.cover z
  obtain ⟨D, h₀, h₁, h₂⟩ := P.join_in_fiber (hL.nontrivial (proj z)).choose_spec.2 hw
  rw [hw'] at h₁
  exact ⟨range g ∪ D, subset_univ _, Or.inl ⟨x, rfl⟩, Or.inr h₁,
    hg.union' ⟨g (proj z), ⟨_,rfl⟩, h₀⟩ h₂⟩

end ProjectiveBundle
end
end LedrappierYoung.Vertical
