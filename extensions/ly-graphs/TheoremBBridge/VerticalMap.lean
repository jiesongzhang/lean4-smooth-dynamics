import TheoremBBridge.VerticalAtlas

/-!
# Intrinsic meaning of the lift and of its graph

On a bundle of projective lines, the map induced by the differential
is exactly Mathlib's projectivization of the linear map. The graph
value is the line whose underlying subspace is the invariant subspace.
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

namespace LineFibers
variable {M N : Type} [MetricSpace M] [ChartedSpace E(3) M] [IsManifold I(3) ∞ M]
    {proj : N → M} {f : M ≃ M} {F : N ≃ N}
    {L : ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}

/-- The center section can be expressed without choosing a generator. -/
theorem graph_eq (Q : LineFibers proj) (hL : InvariantTangentLine 3 f L) (x : M)
    {l : Projectivization ℝ (TangentSpace I(3) x)} (hl : l.submodule = L x) :
    ProjectiveBundle.graph (f := f) (ray Q) hL x = (Q x l).val := by
  obtain ⟨hv, hn⟩ := (hL.nontrivial x).choose_spec
  rw [ProjectiveBundle.graph, ray_eq Q hn]
  apply congrArg (fun p => (Q x p).val)
  apply Projectivization.submodule_injective
  rw [hl, Projectivization.submodule_mk]
  exact (hL.span hv hn).symm

/-- The action on actual projective points is equivalent to equivariance on rays. -/
theorem rayAction_iff (Q : LineFibers proj) (hf : ContMDiff I(3) I(3) 1 f)
    (hi : ContMDiff I(3) I(3) 1 f.symm) :
    RayAction 3 F f (ray Q) ↔
      ∀ x l, F (Q x l).val =
        (Q (f x) (Projectivization.map (mfderiv I(3) I(3) f x).toLinearMap
          (tangent_injective hf hi x) l)).val := by
  constructor
  · intro h x l
    rw [← l.mk_rep, Projectivization.map_mk, ← ray_eq Q, ← ray_eq Q]
    exact h _ _ l.rep_ne_zero
  · intro h x v hv
    have he := h x (Projectivization.mk ℝ v hv)
    rw [Projectivization.map_mk, ← ray_eq Q, ← ray_eq Q] at he
    exact he

variable [MetricSpace N] [ChartedSpace E(5) N] [RiemannianBundle TX(3,M)]

theorem diffeo_map (Q : LineFibers proj) (h : Affine.Atlas (ray Q))
    (f : M ≃ₘ^2⟮I(3), I(3)⟯ M) (x : M) (l : Projectivization ℝ (TangentSpace I(3) x)) :
    ((model Q h).one.diffeo f) (Q x l).val =
      (Q (f x) (Projectivization.map (mfderiv I(3) I(3) f x).toLinearMap
        (tangent_injective (f := f.toEquiv) (f.contMDiff.of_le (by decide))
          (f.symm.contMDiff.of_le (by decide)) x) l)).val :=
  (rayAction_iff Q (f := f.toEquiv) (F := ((model Q h).one.diffeo f).toEquiv)
    (f.contMDiff.of_le (by decide)) (f.symm.contMDiff.of_le (by decide))).mp
    ((model Q h).one.diffeo_action f) x l

end LineFibers

end
end LedrappierYoung.Vertical
