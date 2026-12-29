module

public import PesinBridge.DenseProjection

/-!
# Completing the projected coordinates

A linear projection with a neighborhood in its range can serve as the
first coordinate of a linear chart on the full ambient space. The second
coordinate has the complementary dimension, including dimension zero.
-/

@[expose] public section

open Set Module

namespace InvariantGraphs

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)

/-- Complement an open-range projection by coordinates on its kernel. -/
theorem exists_complement_projection {k du : ℕ} (A : E(k) →L[ℝ] E(du))
    (ho : (interior (range A)).Nonempty) :
    ∃ e : E(k) ≃L[ℝ] (E(du) × E(k-du)), ∀ z, (e z).1 = A z := by
  let L := A.toLinearMap
  have hr : L.range = ⊤ := L.range.eq_top_of_nonempty_interior' ho
  have hd := L.finrank_range_add_finrank_ker
  rw [hr, finrank_top, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at hd
  have hdim : finrank ℝ L.ker = finrank ℝ E(k-du) := by
    rw [finrank_euclideanSpace_fin]
    omega
  let e := LinearEquiv.ofFinrankEq L.ker E(k-du) hdim
  obtain ⟨B, hB⟩ := L.ker.subtype.exists_leftInverse_of_injective L.ker.ker_subtype
  let T := L.prod (e.toLinearMap.comp B)
  have hi : Function.Injective T := by
    refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
    intro z hz
    have hz₀ : L z = 0 := congrArg Prod.fst hz
    have hz₁ : e (B z) = 0 := congrArg Prod.snd hz
    let u : L.ker := ⟨z, hz₀⟩
    have hu : B z = u := DFunLike.congr_fun hB u
    rw [hu] at hz₁
    exact congrArg Subtype.val (e.injective (hz₁.trans e.map_zero.symm))
  have hd' : finrank ℝ E(k) = finrank ℝ (E(du) × E(k-du)) := by
    rw [finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, ← hdim, hd]
  have hs : Function.Surjective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd').mp hi
  exact ⟨(LinearEquiv.ofBijective T ⟨hi, hs⟩).toContinuousLinearEquiv, fun _ => rfl⟩

end InvariantGraphs
