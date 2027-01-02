/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.ExponentialProduct

/-!
# Coordinates on the intersection with the neutral subgroup

Both subgroups are linear in exponential coordinates. Restrict these
coordinates to their intersection. Division is smooth by the ambient
group law and linear projection back to the intersection.
-/

@[expose] public section

open Function
open scoped ContDiff

namespace SmoothDynamics.RankOne

variable {G : Type*} [Group G] [TopologicalSpace G] {L : Type}
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    (e : L ≃ₜ G) {J T : Submodule ℝ L} {N C : Subgroup G}

/-- The intersection expressed as a subspace of the neutral coordinates. -/
abbrev NeutralDirections (J T : Submodule ℝ L) := J.comap T.subtype

/-- The coordinate chart of the change-of-origin group with the two
identities needed for the averaging and local freeness arguments. -/
theorem neutral_logarithm (h₀ : e 0 = 1) (hi : ∀ v, e (-v) = (e v)⁻¹)
    (hm : ContDiff ℝ ∞ (fun p : L × L ↦ e.symm (e p.1 * e p.2)))
    (hl : ∀ (v : L) (t s : ℝ), e ((t + s) • v) = e (t • v) * e (s • v))
    (hN : ∀ v, e v ∈ N ↔ v ∈ J) (hC : ∀ v, e v ∈ C ↔ v ∈ T) :
    ∃ u : N.comap C.subtype ≃ₜ NeutralDirections J T, u.symm 0 = 1 ∧
      ContDiff ℝ ∞ (fun p : NeutralDirections J T × NeutralDirections J T ↦
        u (u.symm p.1 * (u.symm p.2)⁻¹)) ∧
      ∀ (v : NeutralDirections J T) (t s : ℝ),
        u.symm ((t + s) • v) = u.symm (t • v) * u.symm (s • v) := by
  let V := NeutralDirections J T
  let d : T ≃ₜ C := e.subtype fun v ↦ (hC v).symm
  let u : V ≃ₜ N.comap C.subtype := d.subtype fun v ↦ (hN v).symm
  let A : V →L[ℝ] L := T.subtypeL.comp V.subtypeL
  have he (v : V) : ((u v : C) : G) = e (A v) := rfl
  refine ⟨u.symm, Subtype.ext (Subtype.ext h₀), ?_, ?_⟩
  · have hA : Injective A := fun _ _ h ↦ Subtype.ext (Subtype.ext h)
    obtain ⟨r, hr⟩ := A.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hA)
    let π := r.toContinuousLinearMap
    have hπ (v : V) : π (A v) = v := DFunLike.congr_fun hr v
    have hπ' (g : N.comap C.subtype) : π (e.symm ((g : C) : G)) = u.symm g := by
      obtain ⟨v, rfl⟩ := u.surjective g
      rw [he, e.symm_apply_apply, hπ, u.symm_apply_apply]
    let f := fun p : V × V ↦ (A p.1, -A p.2)
    have hf : ContDiff ℝ ∞ f :=
      (A.contDiff.comp contDiff_fst).prodMk (A.contDiff.comp contDiff_snd).neg
    have hfun : (fun p : V × V ↦ u.symm (u p.1 * (u p.2)⁻¹)) =
        π ∘ (fun p : L × L ↦ e.symm (e p.1 * e p.2)) ∘ f := by
      funext p
      rw [← hπ']
      change π (e.symm (((u p.1 : C) : G) * ((u p.2 : C) : G)⁻¹)) =
        π (e.symm (e (A p.1) * e (-A p.2)))
      rw [he, he, hi]
    exact hfun.symm ▸ π.contDiff.comp (hm.comp hf)
  · intro v t s
    apply Subtype.ext
    apply Subtype.ext
    change e (A ((t + s) • v)) = e (A (t • v)) * e (A (s • v))
    rw [map_smul A, map_smul A, map_smul A, hl]

end SmoothDynamics.RankOne
