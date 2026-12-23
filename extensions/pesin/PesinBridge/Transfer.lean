import RenormalisationCLT.Pesin.Defs.Unstable

/-!
# Projection in immersed leaf coordinates

A germ of a lift through an immersed leaf determines the differential of
the lift. A bijection of the two tangent images therefore gives an
invertible coordinate derivative, without assuming equal leaf dimensions.
-/

open Filter Topology Set Manifold
open scoped ContDiff Manifold
open RenormalisationCLT.Pesin

namespace SmoothDynamics.Pesin

private theorem bijective_of_range_bijOn {U V X Y : Type*}
    {a : U → X} {b : V → Y} {p : X → Y} {q : U → V}
    (ha : Function.Injective a) (hb : Function.Injective b)
    (h : BijOn p (range a) (range b)) (hd : ∀ u, p (a u) = b (q u)) :
    Function.Bijective q := by
  constructor
  · intro u v huv
    exact ha (h.injOn (mem_range_self u) (mem_range_self v)
      ((hd u).trans ((congrArg b huv).trans (hd v).symm)))
  · intro v
    obtain ⟨_, ⟨u, rfl⟩, hu⟩ := h.surjOn (mem_range_self v)
    exact ⟨u, hb ((hd u).symm.trans hu)⟩

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {N M : Type*} [MetricSpace N] [ChartedSpace H N] [MetricSpace M] [ChartedSpace H' M]
  {α β : ℝ} (P : ImmersedLeaf I N β) (L : ImmersedLeaf J M α)

local notation "U" => EuclideanSpace ℝ (Fin P.dim)
local notation "V" => EuclideanSpace ℝ (Fin L.dim)

variable {proj : N → M} {g : EuclideanSpace ℝ (Fin P.dim) → EuclideanSpace ℝ (Fin L.dim)}

/-- Chain rule for a local lift. The germ and the value at zero identify
the target fibers at the two descriptions of the common center. -/
theorem leaf_projection_chain (hg : ContDiffAt ℝ 1 g 0) (hg0 : g 0 = 0)
    (hproj : ContMDiff I J 1 proj)
    (hgerm : ∀ᶠ u in 𝓝 0, L.param (g u) = proj (P.param u)) (u : U) :
    mfderiv I J proj (P.param 0) (mfderiv 𝓘(ℝ, U) I P.param 0 u) =
      mfderiv 𝓘(ℝ, V) J L.param 0 (fderiv ℝ g 0 u) := by
  have he : proj ∘ P.param =ᶠ[𝓝 0] L.param ∘ g := (show L.param ∘ g =ᶠ[𝓝 0] proj ∘ P.param
    from hgerm).symm
  have hP := mfderiv_comp_apply 0 (hproj.mdifferentiable one_ne_zero (P.param 0))
    (P.holder.1.mdifferentiable one_ne_zero 0) u
  have hL := mfderiv_comp_apply 0 (L.holder.1.mdifferentiable one_ne_zero (g 0))
    (mdifferentiableAt_iff_differentiableAt.mpr (hg.differentiableAt one_ne_zero)) u
  rw [mfderiv_eq_fderiv] at hL
  have hcenter := mfderiv_congr_point (I := 𝓘(ℝ, V)) (I' := J) (f := L.param) hg0
  have hcomp := he.mfderiv_eq (I := 𝓘(ℝ, U)) (I' := J)
  refine hP.symm.trans ?_
  rw [hcomp]
  exact hL.trans (congrArg (fun A : V →L[ℝ] E' => A (fderiv ℝ g 0 u)) hcenter)

/-- A tangent bijection at the center descends to an isomorphism of
the coordinate spaces of the two immersed leaves. -/
theorem leaf_projection_deriv (hg : ContDiffAt ℝ 1 g 0) (hg0 : g 0 = 0)
    (hproj : ContMDiff I J 1 proj)
    (hgerm : ∀ᶠ u in 𝓝 0, L.param (g u) = proj (P.param u))
    (h : BijOn (mfderiv I J proj (P.param 0))
      (range (mfderiv 𝓘(ℝ, U) I P.param 0)) (range (mfderiv 𝓘(ℝ, V) J L.param 0))) :
    Function.Bijective (fderiv ℝ g 0) ∧ P.dim = L.dim := by
  have hb : Function.Bijective (fderiv ℝ g 0) := bijective_of_range_bijOn
    (P.immersion 0) (L.immersion 0) h (leaf_projection_chain P L hg hg0 hproj hgerm)
  exact ⟨hb, by simpa only [finrank_euclideanSpace_fin] using
    (LinearEquiv.ofBijective (fderiv ℝ g 0).toLinearMap hb).finrank_eq⟩

end SmoothDynamics.Pesin
