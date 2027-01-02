module

public import Billiards.Packing
public import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# A smooth side from countably many disjoint corrections (§4)

The derivative bound after multiplication by the cutoff is the input.
The sum is proved smooth even at accumulation points, without assuming
local finiteness. Packing supplies a summable majorant for each order.
-/

@[expose] public section
noncomputable section
open scoped ContDiff Topology
open Filter
namespace Billiards.Gluing
open Coding

/-- This bound is uniform in the branch scale l. -/
theorem quadratic_saving (k l M : ℕ) :
    (2:ℝ)^(k*l) / 2^(2*(M+l^2)) ≤ 2^(k^2) / 2^(2*M) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity), ← pow_add, ← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  nlinarith [show 2*k*l ≤ k^2 + l^2 by
      exact_mod_cast (show 2 * (k:ℤ) * l ≤ (k:ℤ)^2 + (l:ℤ)^2 by nlinarith [sq_nonneg ((k:ℤ)-l)])]

def major (C : ℕ → ℝ) (M k : ℕ) : ℝ :=
  C k * ((2:ℝ)^(k^2) / 2^(2*M))

theorem major_nonneg {C : ℕ → ℝ} (hC : ∀ j, 0 ≤ C j) (M k : ℕ) :
    0 ≤ major C M k := mul_nonneg (hC k) (by positivity)

theorem point_bound {r : ℝ} {l : ℕ} (hr : 0 < r) (hl : 1 / (2:ℝ)^l ≤ r)
    (C : ℕ → ℝ) (hc : ∀ k, 0 ≤ C k) (M k : ℕ) :
    C k * r * (r ^ k)⁻¹ / 2^(2*(M+l^2)) ≤ major C M k * r := by
  have hs : r⁻¹ ≤ 2^l := by
    rw [inv_eq_one_div,div_le_iff₀ hr,mul_comm]
    exact (div_le_iff₀ (by positivity)).mp hl
  have hp : (r ^ k)⁻¹ ≤ 2^(k*l) := by
    rw [← inv_pow, Nat.mul_comm k l,pow_mul]
    exact pow_le_pow_left₀ (by positivity) hs k
  calc
    _ = C k * r * ((r ^ k)⁻¹ / 2^(2*(M+l^2))) := by ring
    _ ≤ C k * r * (2^(k^2) / 2^(2*M)) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hc k) hr.le)
      exact (div_le_div_of_nonneg_right hp (by positivity)).trans (quadratic_saving k l M)
    _ = _ := by unfold major; ring

/-- Each summand is smooth, vanishes outside the enlarged beam and has
an order-dependent bound at its own width. -/
structure Side {ι : Type*} (B : ι → Beam) (f : ι → ℝ → ℝ)
    (lo hi : ℝ) (M : ℕ) (C : ℕ → ℝ) (l : ι → ℕ) : Prop where
  sep : ∀ ⦃i j⦄, i ≠ j → (B i).Separated (B j)
  bounds : lo ≤ hi
  left : ∀ i, lo ≤ (B i).left
  right : ∀ i, (B i).left + (B i).width ≤ hi
  small : ∀ i, 1 / (2:ℝ)^(l i) ≤ (B i).width
  nonneg : ∀ k, 0 ≤ C k
  smooth : ∀ i, ContDiff ℝ ∞ (f i)
  support : ∀ i x, x ∉ (B i).enlarged → f i x = 0
  derivative : ∀ k i x, ‖iteratedDeriv k (f i) x‖ ≤
    C k * (B i).width * ((B i).width ^ k)⁻¹ / 2^(2*(M+(l i)^2))

variable {ι : Type*} {B : ι → Beam} {f : ι → ℝ → ℝ}
    {lo hi : ℝ} {M : ℕ} {C : ℕ → ℝ} {l : ι → ℕ}

def correction (f : ι → ℝ → ℝ) (x : ℝ) : ℝ := ∑' i, f i x

namespace Side
variable (S : Side B f lo hi M C l)
include S

theorem width_summable : Summable (fun i ↦ (B i).width) :=
  Beam.summable_width B S.sep _ _ S.bounds S.left S.right

theorem dominates (k : ℕ) (i : ι) (x : ℝ) :
    ‖iteratedFDeriv ℝ k (f i) x‖ ≤ major C M k * (B i).width := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact (S.derivative k i x).trans (point_bound (B i).pos (S.small i) C S.nonneg M k)

theorem smooth_sum : ContDiff ℝ ∞ (correction f) := by
  exact contDiff_tsum (N := ⊤) (v := fun k i ↦ major C M k * (B i).width)
    S.smooth (fun k _ ↦ S.width_summable.mul_left _)
      (fun k i x _ ↦ S.dominates k i x)

theorem sum_bound (k : ℕ) (x : ℝ) :
    ‖iteratedDeriv k (correction f) x‖ ≤ major C M k * (hi-lo) := by
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  unfold correction
  rw [iteratedFDeriv_tsum_apply (N := ⊤) (v := fun j i ↦ major C M j * (B i).width)
    S.smooth (fun j _ ↦ S.width_summable.mul_left _)
    (fun j i y _ ↦ S.dominates j i y) (k := k) le_top]
  have hs := S.width_summable.mul_left (major C M k)
  have h₁ := fun i ↦ S.dominates k i x
  have h₂ := hs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) h₁
  refine (norm_tsum_le_tsum_norm h₂).trans ((h₂.tsum_le_tsum h₁ hs).trans ?_)
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (Beam.tsum_width_le B S.sep _ _ S.bounds S.left S.right)
    (major_nonneg S.nonneg M k)

theorem on_beam (i : ι) {x : ℝ} (hx : x ∈ (B i).enlarged) :
    correction f x = f i x := by
  refine tsum_eq_single i fun j hji ↦ S.support j x ?_
  exact fun hj ↦ Set.disjoint_left.mp (S.sep hji).disjoint hj hx

theorem on_body (i : ι) {x : ℝ} (hx : x ∈ (B i).body) :
    correction f =ᶠ[𝓝 x] f i := by
  have hm : x ∈ Set.Ioo (B i).lower (B i).upper := by
    change (B i).left ≤ x ∧ x ≤ (B i).left + (B i).width at hx
    unfold Beam.lower Beam.upper
    constructor <;> linarith [(B i).pos]
  filter_upwards [isOpen_Ioo.mem_nhds hm] with y hy
  exact S.on_beam _ (Set.Ioo_subset_Icc_self hy)

theorem positive_curvature (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g)
    {x : ℝ} (h : major C M 2 * (hi-lo) < iteratedDeriv 2 g x) :
    0 < iteratedDeriv 2 (g + correction f) x := by
  have cg : ContDiff ℝ 2 g := hg.of_le (by norm_num)
  have cf : ContDiff ℝ 2 (correction f) := S.smooth_sum.of_le (by norm_num)
  rw [iteratedDeriv_add cg.contDiffAt cf.contDiffAt]
  have hh := S.sum_bound 2 x
  rw [Real.norm_eq_abs] at hh
  linarith [(abs_le.mp hh).1]

end Side
end Billiards.Gluing
