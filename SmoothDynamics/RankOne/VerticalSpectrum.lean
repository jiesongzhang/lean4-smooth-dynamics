/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.ContractingVector
public import SmoothDynamics.RankOne.Deformation

/-!
# Hyperbolicity on the translation directions

At a fixed point of the expansive element the vector action intertwines
the linear representation with the original action. An isolated
stabilizer excludes unit eigenvalues there. Since the entire kernel
acts trivially on the translation space, a unit eigenvector of the
remaining generator would give a unit eigenvector for every group
element. This argument does not require commutativity of the group.
-/

@[expose] public section

open Function Filter
open scoped Topology TensorProduct

namespace SmoothDynamics.RankOne.VerticalData

variable {Γ X Y V : Type*} [Group Γ] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddAction V X] (D : VerticalData Γ X Y V)

private theorem unit_eigenvector {K : Set Γ} {g : Γ}
    (hgen : Subgroup.closure (insert g K) = ⊤)
    (hk : ∀ b ∈ K, ∀ u, D.L b u = u)
    {μ : ℂ} (hμ : ‖μ‖ = 1) {v : ℂ ⊗[ℝ] V} (hv : (D.L g).toLinearMap.baseChange ℂ v = μ • v)
    (a : Γ) : ∃ z : ℂ, ‖z‖ = 1 ∧ (D.L a).toLinearMap.baseChange ℂ v = z • v := by
  let T (b : Γ) := (D.L b).toLinearMap.baseChange ℂ
  have hmul (b c : Γ) : T (b * c) = T b * T c := by
    unfold T
    rw [map_mul]
    exact LinearMap.baseChange_mul _ _
  have hone : T 1 = 1 := by
    unfold T
    rw [map_one]
    exact LinearMap.baseChange_one _ _
  have ha : a ∈ Subgroup.closure (insert g K) := by rw [hgen]; exact Subgroup.mem_top _
  change ∃ z : ℂ, ‖z‖ = 1 ∧ T a v = z • v
  induction ha using Subgroup.closure_induction with
  | mem b hb =>
    rcases Set.mem_insert_iff.mp hb with rfl | hb
    · exact ⟨μ, hμ, hv⟩
    have he : D.L b = 1 := ContinuousLinearMap.ext (hk b hb)
    have ht : T b = T 1 := by unfold T; rw [he, map_one]
    exact ⟨1, norm_one, by rw [ht, hone, one_apply_eq_self, one_smul]⟩
  | one => exact ⟨1, norm_one, by rw [hone, one_apply_eq_self, one_smul]⟩
  | mul b c _ _ hb hc =>
    obtain ⟨s, hs, hb⟩ := hb
    obtain ⟨t, ht, hc⟩ := hc
    refine ⟨t * s, by rw [norm_mul, hs, ht, one_mul], ?_⟩
    rw [hmul, mul_apply_eq_comp, hc, map_smul, hb, smul_smul]
  | inv b _ hb =>
    obtain ⟨s, hs, hb⟩ := hb
    have hn : s ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_eq hs.symm)
    refine ⟨s⁻¹, by rw [norm_inv, hs, inv_one], ?_⟩
    have he : s • T b⁻¹ v = v := by
      rw [← map_smul, ← hb, ← mul_apply_eq_comp, ← hmul, inv_mul_cancel, hone,
        one_apply_eq_self]
    exact (inv_smul_smul₀ hn _).symm.trans (congrArg (s⁻¹ • ·) he)

/-- The vertical generator is hyperbolic as soon as one element acts
expansively with a fixed point having isolated translation stabilizer. -/
theorem offUnitCircle [MetricSpace X] [ContinuousVAdd V X]
    {a : Γ} {ε : ℝ} (ha : ExpansiveAt (D.ρ a) ε)
    {x : X} (hx : D.ρ a x = x) (hfree : ∀ᶠ v : V in 𝓝 0, v +ᵥ x = x → v = 0)
    {K : Set Γ} {g : Γ} (hgen : Subgroup.closure (insert g K) = ⊤)
    (hL : ∀ b ∈ K, ∀ u, D.L b u = u) : OffUnitCircle (D.L g).toLinearMap := by
  intro μ hμ he
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  obtain ⟨z, hz, hv'⟩ := D.unit_eigenvector hgen hL he hv.apply_eq_smul a
  have hze : Module.End.HasEigenvalue ((D.L a).toLinearMap.baseChange ℂ) z := by
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := v)
    exact ⟨Module.End.mem_eigenspace_iff.mpr hv', hv.2⟩
  refine ha.model_hyperbolic (ψ := fun v : V => v +ᵥ x) ?_ ?_ ?_ hze hz
  · exact (continuous_id.vadd continuous_const).continuousAt
  · simpa only [zero_vadd] using hfree
  · intro v
    rw [D.covariance, hx]
    rfl

end SmoothDynamics.RankOne.VerticalData
