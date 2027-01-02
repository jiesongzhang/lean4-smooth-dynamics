module

public import Billiards.Cutoff
public import Billiards.Gluing

/-!
# Passing from analytic errors to smooth corrections

The two factors in each Leibniz term lose precisely k powers of the same
width. The constants depend only on the unscaled bump and on the given
derivative constants.
-/

@[expose] public section
noncomputable section
open Filter
open scoped ContDiff Topology ENat
namespace Billiards.Gluing
open Coding

def patchCost (C : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k+1), (k.choose i : ℝ) * bumpCost i * C (k-i)

theorem patchCost_nonneg {C : ℕ → ℝ} (h : ∀ i, 0 ≤ C i) (k : ℕ) : 0 ≤ patchCost C k :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (bump_bound i).choose_spec.1) (h _)

theorem patch_estimate (I : Beam) (g : ℝ → ℝ) (C : ℕ → ℝ) (m : ℕ)
    (hc : ∀ i, 0 ≤ C i) (hg : ∀ x ∈ I.enlarged, ContDiffAt ℝ ∞ g x)
    (hd : ∀ k y, y ∈ I.enlarged → ‖iteratedDeriv k g y‖ ≤
      C k * I.width * (I.width ^ k)⁻¹ / 2^m) (k : ℕ) (x : ℝ) :
    ‖iteratedDeriv k (patch I g) x‖ ≤
      patchCost C k * I.width * (I.width ^ k)⁻¹ / 2^m := by
  have hp := I.pos
  by_cases hx : x ∈ I.enlarged
  · have he : (k : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast (le_top : (k:ℕ∞) ≤ ⊤)
    unfold patch
    rw [iteratedDeriv_mul ((mask_smooth I).contDiffAt.of_le he) ((hg _ hx).of_le he)]
    unfold patchCost
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_div]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
    have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [norm_mul,norm_mul,Real.norm_natCast]
    refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left (mask_bound I i hx)
      (Nat.cast_nonneg (k.choose i))) (hd (k-i) x hx) (norm_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) ((norm_nonneg _).trans (mask_bound I i hx)))) ?_
    have heq : (I.width ^ k)⁻¹ = (I.width ^ i)⁻¹ * (I.width ^ (k-i))⁻¹ := by
      rw [← mul_inv, ← pow_add, Nat.add_sub_of_le hi']
    rw [heq]
    exact le_of_eq (by ring)
  · rw [(patch_zero I g hx).iteratedDeriv_eq k]
    have hh := patchCost_nonneg hc k
    change ‖iteratedDeriv k (0 : ℝ → ℝ) x‖ ≤ _
    rw [iteratedDeriv_const_zero,norm_zero]
    positivity

variable {ι : Type*} {B : ι → Beam} {lo hi : ℝ} {M : ℕ} {C : ℕ → ℝ} {l : ι → ℕ}

structure LocalErrors (B : ι → Beam) (g : ι → ℝ → ℝ)
    (lo hi : ℝ) (M : ℕ) (C : ℕ → ℝ) (l : ι → ℕ) : Prop where
  sep : ∀ ⦃i j⦄, i ≠ j → (B i).Separated (B j)
  bounds : lo ≤ hi
  left : ∀ i, lo ≤ (B i).left
  right : ∀ i, (B i).left + (B i).width ≤ hi
  small : ∀ i, 1 / (2:ℝ)^(l i) ≤ (B i).width
  nonneg : ∀ k, 0 ≤ C k
  regular : ∀ i x, x ∈ (B i).enlarged → ContDiffAt ℝ ∞ (g i) x
  estimate : ∀ i k y, y ∈ (B i).enlarged → ‖iteratedDeriv k (g i) y‖ ≤
    C k * (B i).width * ((B i).width ^ k)⁻¹ / 2^(2*(M+(l i)^2))

namespace LocalErrors
variable {g : ι → ℝ → ℝ} (L : LocalErrors B g lo hi M C l)
include L

theorem patched : Side B (fun i ↦ patch (B i) (g i)) lo hi M (patchCost C) l where
  sep := L.sep
  bounds := L.bounds
  left := L.left
  right := L.right
  small := L.small
  nonneg := patchCost_nonneg L.nonneg
  smooth i := patch_smooth _ _ (L.regular i)
  support _ _ hx := (patch_zero _ _ hx).eq_of_nhds
  derivative k i x := patch_estimate (B i) (g i) C _ L.nonneg
    (L.regular i) (L.estimate i) k x

theorem matches_on_body (i : ι) {x : ℝ} (hx : x ∈ (B i).body) :
    correction (fun j ↦ patch (B j) (g j)) =ᶠ[𝓝 x] g i :=
  (L.patched.on_body i hx).trans (patch_exact _ _ hx)

end LocalErrors
end Billiards.Gluing
