module

public import Billiards.EntropyUnique
public import Billiards.EntropyOval

/-! # Recovering the side normals from the optical slopes

A derivative of a curve in the body at a boundary point is orthogonal to
the supporting normal there. In a plane, this orthogonality and the sign
of one component determine the normal uniquely.
-/

@[expose] public section

noncomputable section
namespace Billiards.Entropy

open Billiards.Optics Filter
open scoped InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {f : Frame E} {u v n : E} {s : ℝ}

theorem Oval.orthogonal (O : Oval E) {γ : ℝ → E} {y : ℝ}
    (hp : γ y ∈ frontier O.body) (inside : ∀ᶠ t in 𝓝 y, γ t ∈ O.body)
    (h : HasDerivAt γ v y) : ⟪v, O.normal (γ y)⟫_ℝ = 0 := by
  have localMax : IsLocalMax (fun t => ⟪γ t, O.normal (γ y)⟫_ℝ) y := by
    filter_upwards [inside] with t ht
    exact sub_nonpos.mp (by rw [← inner_sub_left]; exact O.support _ hp _ ht)
  have hd := h.inner ℝ (hasDerivAt_const y (O.normal (γ y)))
  simpa using localMax.hasDerivAt_eq_zero hd

/-- In dimension two the frame spans the ambient space. -/
def Full (f : Frame E) : Prop := ∀ x : E, x = ⟪x,f.H⟫_ℝ • f.H + ⟪x,f.V⟫_ℝ • f.V

namespace Full

variable (full : Full f)
include full

theorem tangent_orthogonal (hv : ⟪v, f.tangent s⟫_ℝ = 0) :
    v = ⟪v,f.H⟫_ℝ • (f.H - s • f.V) := by
  rw [Frame.tangent, inner_add_right, real_inner_smul_right] at hv
  calc
    v = _ := full v
    _ = _ := by
      have ht : ⟪v,f.V⟫_ℝ = -(⟪v,f.H⟫_ℝ * s) := by linarith
      rw [ht, neg_smul, smul_sub, smul_smul, sub_eq_add_neg]

theorem normal_eq (hn : ‖n‖ = 1) (tn : ⟪n, f.tangent s⟫_ℝ = 0)
    (tv : ⟪v, f.tangent s⟫_ℝ = 0)
    (sign : 0 < ⟪v,f.H⟫_ℝ / ⟪n,f.H⟫_ℝ) :
    n = dir v := by
  have ne : ⟪n,f.H⟫_ℝ ≠ 0 := by
    intro h
    rw [h, div_zero] at sign
    exact lt_irrefl _ sign
  have eq : v = (⟪v,f.H⟫_ℝ / ⟪n,f.H⟫_ℝ) • n := by
    calc
      v = _ := full.tangent_orthogonal tv
      _ = _ := by
        conv_rhs => arg 2; rw [full.tangent_orthogonal tn]
        rw [smul_smul, div_mul_cancel₀ _ ne]
  exact (congrArg dir eq).trans (dir_unit_mul hn sign) |>.symm

theorem bisector_left (hn : ‖n‖ = 1) (side : ⟪n,f.H⟫_ℝ < 0)
    (tn : ⟪f.tangent (f.slope u), n⟫_ℝ = 0) (forward : 0 ≤ ⟪u,f.H⟫_ℝ) :
    n = dir (-f.H - u) := by
  apply full.normal_eq hn (s := f.slope u)
  · rwa [real_inner_comm]
  · rw [show -f.H - u = -(u+f.H) by abel, inner_neg_left,
      (f.tangent_equation forward _).mpr rfl, neg_zero]
  · rw [inner_sub_left, inner_neg_left, real_inner_self_eq_norm_sq, f.h_unit]
    exact div_pos_of_neg_of_neg (by linarith) side

theorem bisector_right (hn : ‖n‖ = 1) (side : 0 < ⟪n,f.H⟫_ℝ)
    (tn : ⟪f.tangent (f.slope u), n⟫_ℝ = 0) (forward : 0 ≤ ⟪u,f.H⟫_ℝ) :
    n = dir (u + f.H) := by
  apply full.normal_eq hn (s := f.slope u)
  · rwa [real_inner_comm]
  · exact (f.tangent_equation forward _).mpr rfl
  · rw [inner_add_left, real_inner_self_eq_norm_sq, f.h_unit]
    exact div_pos (by linarith) side

theorem horizontal {a b : E} (ha : ‖a - -f.H‖ ≤ (1:ℝ)/64) (hb : ‖b - f.H‖ ≤ (1:ℝ)/64)
    (height : ⟪a,f.V⟫_ℝ = ⟪b,f.V⟫_ℝ) : a ≠ b ∧ dir (a-b) = -f.H := by
  have left := (le_abs_self _).trans (abs_real_inner_le_norm (a - -f.H) f.H)
  have right := (neg_le_abs _).trans (abs_real_inner_le_norm (b - f.H) f.H)
  rw [inner_sub_left, inner_neg_left, real_inner_self_eq_norm_sq, f.h_unit] at left
  rw [inner_sub_left, real_inner_self_eq_norm_sq, f.h_unit] at right
  have sign : 0 < -⟪a-b,f.H⟫_ℝ := by rw [inner_sub_left]; linarith
  have h : a ≠ b := by
    intro eq
    simp [eq] at sign
  have hv : ⟪a-b,f.V⟫_ℝ = 0 := by rw [inner_sub_left, height, sub_self]
  have eq : a - b = (-⟪a-b,f.H⟫_ℝ) • (-f.H) :=
    (full (a-b)).trans (by rw [hv, zero_smul, add_zero, neg_smul, smul_neg, neg_neg])
  exact ⟨h, (congrArg dir eq).trans (dir_unit_mul (by rw [norm_neg, f.h_unit]) sign)⟩

end Full
end Billiards.Entropy
