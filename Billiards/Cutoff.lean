module

public import Billiards.Intervals
public import Mathlib.Analysis.Calculus.BumpFunction.Basic

/-!
# One smooth cutoff at the physical width of each beam

The plateau strictly contains the unit interval. The outer support is
strictly inside the enlarged interval. Thus neither values nor slopes
are lost at the two endpoints of the beam.
-/

@[expose] public section
noncomputable section
open Filter Set
open scoped ContDiff Topology
namespace Billiards.Gluing
open Coding

def bump : ContDiffBump ((1:ℝ)/2) := ⟨9/16,11/16,by norm_num,by norm_num⟩

def unitCoord (I : Beam) (y : ℝ) := I.width⁻¹ * (y - I.left)
def mask (I : Beam) (y : ℝ) := bump (unitCoord I y)

theorem coord_cont (I : Beam) : Continuous (unitCoord I) := by
  unfold unitCoord
  fun_prop

theorem mask_smooth (I : Beam) : ContDiff ℝ ∞ (mask I) := by
  have hc : ContDiff ℝ ∞ (unitCoord I) := by unfold unitCoord; fun_prop
  exact bump.contDiff.comp hc

theorem coord_body (I : Beam) {x : ℝ} (hx : x ∈ I.body) :
    unitCoord I x ∈ Icc (0:ℝ) 1 := by
  unfold unitCoord
  rw [Set.mem_Icc, ← div_eq_inv_mul]
  exact ⟨div_nonneg (sub_nonneg.mpr hx.1) I.pos.le,
    (div_le_one I.pos).mpr (by linarith [show x ≤ I.left + I.width from hx.2])⟩

theorem coord_enlarged (I : Beam) (x : ℝ) :
    x ∈ I.enlarged ↔ unitCoord I x ∈ Icc (-(1:ℝ)/4) (5/4) := by
  unfold Beam.enlarged Beam.lower Beam.upper unitCoord
  rw [Set.mem_Icc, Set.mem_Icc, ← div_eq_inv_mul, le_div_iff₀ I.pos, div_le_iff₀ I.pos]
  constructor <;> intro h <;> constructor <;> linarith

theorem mask_one (I : Beam) {x : ℝ} (hx : x ∈ I.body) : mask I =ᶠ[𝓝 x] 1 := by
  have h := coord_body I hx
  have hdist : unitCoord I x ∈ Metric.ball ((1:ℝ)/2) bump.rIn := by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    change -(9/16:ℝ) < _ ∧ _ < (9/16:ℝ)
    constructor <;> linarith [h.1,h.2]
  exact (bump.eventuallyEq_one_of_mem_ball hdist).comp_tendsto (coord_cont I).continuousAt

theorem mask_zero (I : Beam) {x : ℝ} (hx : x ∉ I.enlarged) : mask I =ᶠ[𝓝 x] 0 := by
  have ev : ∀ᶠ y in 𝓝 x, y ∉ I.enlarged :=
    (isClosed_Icc.isOpen_compl.mem_nhds hx)
  filter_upwards [ev] with y hy
  apply bump.zero_of_le_dist
  rw [Real.dist_eq]
  rw [coord_enlarged,Set.mem_Icc] at hy
  change 11/16 ≤ |unitCoord I y - 1/2|
  by_contra! hs
  exact hy (by constructor <;> linarith [(abs_lt.mp hs).1,(abs_lt.mp hs).2])

theorem deriv_mask (I : Beam) (k : ℕ) (y : ℝ) :
    iteratedDeriv k (mask I) y =
      I.width⁻¹ ^ k * iteratedDeriv k (⇑bump) (unitCoord I y) := by
  change iteratedDeriv k (fun z ↦ (fun v ↦ bump (I.width⁻¹*v)) (z-I.left)) y = _
  rw [iteratedDeriv_comp_sub_const (f := fun v : ℝ ↦ bump (I.width⁻¹*v)) (s := I.left),
    iteratedDeriv_comp_const_mul
    (show ContDiff ℝ k (⇑bump) from bump.contDiff)]
  rfl

theorem bump_bound (k : ℕ) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ t ∈ Icc (-(1:ℝ)/4) (5/4), ‖iteratedDeriv k (⇑bump) t‖ ≤ b := by
  have hc : Continuous (iteratedDeriv k (⇑bump)) :=
    (show ContDiff ℝ k (⇑bump) from bump.contDiff).continuous_iteratedDeriv k le_rfl
  obtain ⟨b,hb⟩ := (isCompact_Icc (a := -(1:ℝ)/4) (b := 5/4)).exists_bound_of_continuousOn
    hc.continuousOn
  exact ⟨max b 0,le_max_right _ _,fun t ht ↦ (hb t ht).trans (le_max_left _ _)⟩

def bumpCost (k : ℕ) := (bump_bound k).choose

theorem mask_bound (I : Beam) (k : ℕ) {y : ℝ} (hy : y ∈ I.enlarged) :
    ‖iteratedDeriv k (mask I) y‖ ≤ (I.width ^ k)⁻¹ * bumpCost k := by
  rw [deriv_mask, norm_mul, norm_pow, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr I.pos), inv_pow]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (pow_nonneg I.pos.le _))
  exact (bump_bound k).choose_spec.2 _ ((coord_enlarged I y).mp hy)

/-- A local graph difference is only required to be smooth on the
enlargement. Multiplication produces a global smooth function. -/
def patch (I : Beam) (g : ℝ → ℝ) : ℝ → ℝ := mask I * g

theorem patch_zero (I : Beam) (g : ℝ → ℝ) {x : ℝ} (hx : x ∉ I.enlarged) :
    patch I g =ᶠ[𝓝 x] (fun _ ↦ 0) := by
  filter_upwards [mask_zero I hx] with y hy
  change mask I y = 0 at hy
  change mask I y * g y = 0
  rw [hy,zero_mul]

theorem patch_exact (I : Beam) (g : ℝ → ℝ) {x : ℝ} (hx : x ∈ I.body) :
    patch I g =ᶠ[𝓝 x] g := by
  filter_upwards [mask_one I hx] with y hy
  change mask I y = 1 at hy
  change mask I y * g y = g y
  rw [hy,one_mul]

theorem patch_smooth (I : Beam) (g : ℝ → ℝ)
    (hg : ∀ x ∈ I.enlarged, ContDiffAt ℝ ∞ g x) : ContDiff ℝ ∞ (patch I g) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ I.enlarged
  · exact (mask_smooth I).contDiffAt.mul (hg _ hx)
  · exact contDiffAt_const.congr_of_eventuallyEq (patch_zero I g hx)

end Billiards.Gluing
