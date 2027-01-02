module

public import Billiards.OpticsGevreySum
public import Billiards.OpticsGevreyTransition

@[expose] public section

/-!
# Gevrey localization of the holomorphic errors

We use the same cutoff on every branch. Each derivative of the cutoff
and each derivative of the analytic error costs a single inverse width.
Thus the entire product has the same scaling as either factor.
-/

noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace Billiards.Optics.Gevrey

open Coding

def mask (I : Beam) (x : ℝ) := cutoff (Gluing.unitCoord I x)
def patch (I : Beam) (F : ℂ → ℂ) : ℝ → ℝ := mask I * Gluing.errorAt I F

theorem mask_smooth (I : Beam) : ContDiff ℝ ∞ (mask I) := by
  have hc : ContDiff ℝ ∞ (Gluing.unitCoord I) := by unfold Gluing.unitCoord; fun_prop
  exact cutoff_all.smooth.comp hc

theorem exact_patch (I : Beam) (F : ℂ → ℂ) {x : ℝ} (hx : x ∈ I.body) :
    patch I F =ᶠ[𝓝 x] Gluing.errorAt I F := by
  have h := Gluing.coord_body I hx
  have hu : Gluing.unitCoord I x ∈ Ioo (-(1:ℝ)/16) (17/16) := by
    constructor <;> linarith [h.1,h.2]
  filter_upwards [(Gluing.coord_cont I).continuousAt (isOpen_Ioo.mem_nhds hu)] with y hy
  change Gluing.unitCoord I y ∈ Ioo (-(1:ℝ)/16) (17/16) at hy
  rw [patch,Pi.mul_apply,mask,cutoff_one hy.1.le hy.2.le,one_mul]

theorem zero_patch (I : Beam) (F : ℂ → ℂ) {x : ℝ} (hx : x ∉ I.enlarged) :
    patch I F =ᶠ[𝓝 x] (0 : ℝ → ℝ) := by
  have hh : IsClosed I.enlarged := isClosed_Icc
  filter_upwards [hh.isOpen_compl.mem_nhds hx] with y hy
  change y ∉ I.enlarged at hy
  rw [Gluing.coord_enlarged,mem_Icc] at hy
  have hm : cutoff (Gluing.unitCoord I y) = 0 := by
    apply cutoff_zero
    by_contra! hn
    exact hy (by constructor <;> linarith)
  simp only [patch,Pi.mul_apply,mask,hm,zero_mul,Pi.zero_apply]

theorem mask_bound {C s : ℝ}
    (h : ∀ i t, ‖iteratedDeriv i cutoff t‖ ≤ weight C s i) (I : Beam)
    (i : ℕ) (y : ℝ) :
    ‖iteratedDeriv i (mask I) y‖ ≤ weight C s i * (1*(I.width⁻¹)^i) := by
  change ‖iteratedDeriv i
    (fun z => (fun v => cutoff (I.width⁻¹*v)) (z-I.left)) y‖ ≤ _
  rw [iteratedDeriv_comp_sub_const (f := fun v : ℝ => cutoff (I.width⁻¹*v)) (s := I.left),
    iteratedDeriv_comp_const_mul (show ContDiff ℝ i cutoff from cutoff_all.smooth.of_le (by simp)),
    norm_mul,norm_pow,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr I.pos),one_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (h _ _) (pow_nonneg (inv_pos.mpr I.pos).le _)

theorem cost_bound {D s : ℝ} (_hD : 0 ≤ D) (hs : 1 ≤ s) (j : ℕ) :
    Gluing.cost D j ≤ weight (max 2 D) s j := by
  have he : (j.factorial:ℝ) ≤ (j.factorial:ℝ)^s := by
    simpa using (Real.rpow_le_rpow_of_exponent_le (fact_ge j) hs)
  have hc : (2:ℝ)^j ≤ max 2 D ^ j := pow_le_pow_left₀ (by norm_num) (le_max_left _ _) j
  unfold Gluing.cost weight
  rw [pow_succ',show (j.factorial:ℝ)*D*2^j = D*2^j*(j.factorial:ℝ) by ring]
  exact mul_le_mul (mul_le_mul (le_max_right _ _) hc (by positivity) (by positivity))
    he (Nat.cast_nonneg _) (by positivity)

/-- Disk data using the deeper schedule, before applying the mask. -/
structure Disks {ι : Type} (B : ι → Beam) (P : ι → ℂ → ℂ) (D : ℝ)
    (M : ℕ) (l : ι → ℕ) : Prop where
  nonneg : 0 ≤ D
  hol : ∀ i z, ‖z‖ < 2 → DifferentiableAt ℂ (P i) z
  bound : ∀ i z, ‖z‖ < 2 → ‖P i z‖ ≤ D*(B i).width / 2^(2*(M+depth (l i)))

variable {ι : Type} {B : ι → Beam} {P : ι → ℂ → ℂ} {D lo hi : ℝ}
    {M : ℕ} {l : ι → ℕ}

namespace Disks

variable (H : Disks B P D M l)
include H

theorem smooth_error (i : ι) {x : ℝ} (hx : x ∈ (B i).enlarged) :
    ContDiffAt ℝ ∞ (Gluing.errorAt (B i) (P i)) x :=
  (show ContDiffAt ℂ ∞ _ _ from
    (Gluing.analytic_unscale _ (H.hol i) _ hx).contDiffAt).real_of_complex

theorem smooth_patch (i : ι) : ContDiff ℝ ∞ (patch (B i) (P i)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ (B i).enlarged
  · exact (mask_smooth _).contDiffAt.mul (H.smooth_error i hx)
  · exact contDiffAt_const.congr_of_eventuallyEq (zero_patch _ _ hx)

theorem error_bound {s : ℝ} (hs : 1 ≤ s) (i : ι) (j : ℕ) {x : ℝ}
    (hx : x ∈ (B i).enlarged) :
    ‖iteratedDeriv j (Gluing.errorAt (B i) (P i)) x‖ ≤ weight (max 2 D) s j *
      ((B i).width / 2^(2*(M+depth (l i))) * ((B i).width⁻¹)^j) := by
  have hp := (B i).pos
  have h := Gluing.derivative_bound _ _ (H.hol i) (H.bound i) j x hx
  apply h.trans
  rw [inv_pow,show Gluing.cost D j * (B i).width * ((B i).width^j)⁻¹ /
    2^(2*(M+depth (l i))) =
    Gluing.cost D j * ((B i).width / 2^(2*(M+depth (l i))) * ((B i).width^j)⁻¹) by ring]
  exact mul_le_mul_of_nonneg_right (cost_bound H.nonneg hs j) (by positivity)

theorem patch_bound {s C : ℝ} (hs : 1 < s) (hC : 1 ≤ C)
    (hc : ∀ i x, ‖iteratedDeriv i cutoff x‖ ≤ weight C s i) (i : ι) (j : ℕ) (x : ℝ) :
    ‖iteratedDeriv j (patch (B i) (P i)) x‖ ≤
      weight (2*(C*max 2 D)) s j * (B i).width * ((B i).width^j)⁻¹ / 2^(2*(M+depth (l i))) := by
  have hd : 1 ≤ max 2 D := le_trans (by norm_num : (1:ℝ) ≤ 2) (le_max_left _ _)
  have hk : 1 ≤ 2*(C*max 2 D) := by
    linarith [one_le_mul_of_one_le_of_one_le hC hd]
  have hp := (B i).pos
  by_cases hx : x ∈ (B i).enlarged
  · have ht := scaled_mul hC hd (by linarith : 0 ≤ s)
      (mask_smooth (B i)).contDiffAt (H.smooth_error i hx)
      (a := 1) (b := (B i).width / 2^(2*(M+depth (l i)))) (r := (B i).width⁻¹)
      zero_le_one (by positivity) (by positivity)
      (fun k => mask_bound hc (B i) k x) (fun k => H.error_bound hs.le i k hx) j
    rw [inv_pow] at ht
    exact ht.trans_eq (by ring)
  · rw [(zero_patch (B i) (P i) hx).iteratedDeriv_eq j,iteratedDeriv_const_zero,norm_zero]
    have hh := weight_nonneg (zero_le_one.trans hk) s j
    positivity

theorem profiles (w : Gluing.Placement B lo hi l) :
    Profiles B (fun i => patch (B i) (P i)) lo hi M l := by
  refine ⟨w,H.smooth_patch,fun _ _ hx => (zero_patch _ _ hx).eq_of_nhds,?_⟩
  intro s hs
  obtain ⟨C,hC,hc⟩ := cutoff_all.order s hs
  have hd : 1 ≤ max 2 D := le_trans (by norm_num : (1:ℝ) ≤ 2) (le_max_left _ _)
  have hk : 1 ≤ 2*(C*max 2 D) := by
    linarith [one_le_mul_of_one_le_of_one_le hC hd]
  exact ⟨_,hk,H.patch_bound hs hC hc⟩

/-- The majorant is independent of the depth as well as the disks. -/
theorem uniform_side (w : Gluing.Placement B lo hi l) {C : ℝ} (hC : 1 ≤ C)
    (hc : ∀ i x, ‖iteratedDeriv i cutoff x‖ ≤ weight C 2 i) :
    Gluing.Side B (fun i => patch (B i) (P i)) lo hi M (weight (2*(C*max 2 D)) 2) l := by
  have hp : 0 ≤ 2*(C*max 2 D) := by positivity
  refine ⟨w.sep,w.bounds,w.left,w.right,w.small,weight_nonneg hp 2,H.smooth_patch,
    fun _ _ hx => (zero_patch _ _ hx).eq_of_nhds,?_⟩
  intro j i x
  have hh := weight_nonneg hp 2 j
  have hw := (B i).pos
  have hd := depth_ge (l i)
  exact (H.patch_bound (by norm_num) hC hc i j x).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by omega : 2*(M+(l i)^2) ≤ 2*(M+depth (l i)))))

def insert (B : ι → Beam) (P : ι → ℂ → ℂ) :=
  Gluing.correction (fun i => patch (B i) (P i))

theorem all_orders (w : Gluing.Placement B lo hi l) (hr : hi-lo ≤ 1) :
    AllOrders (insert B P) := (H.profiles w).all_orders hr

theorem agrees (w : Gluing.Placement B lo hi l) (i : ι) {x : ℝ}
    (hx : x ∈ (B i).body) :
    insert B P =ᶠ[𝓝 x] Gluing.errorAt (B i) (P i) := by
  obtain ⟨_,_,h⟩ := (H.profiles w).side
  exact (h.on_body i hx).trans (exact_patch _ _ hx)

end Disks
end Billiards.Optics.Gevrey
