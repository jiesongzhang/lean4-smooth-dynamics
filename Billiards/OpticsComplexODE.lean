module

public import Mathlib

@[expose] public section

/-!
# Holomorphic Picard iteration on a common parameter disk

This version works over an arbitrary complex Banach space. Holomorphic
primitives on the disk produce the Picard iterates. Their uniform limit
is holomorphic by Weierstrass and is fixed by the primitive operator.
-/

noncomputable section

open Metric Set Filter Topology

namespace Billiards.Optics

def disk := ball (0:ℂ) 2

theorem zero_in_disk : (0:ℂ) ∈ disk := by simp [disk]

theorem disk_iff {z : ℂ} : z ∈ disk ↔ ‖z‖ < 2 := by simp [disk]

theorem disk_open : IsOpen disk := isOpen_ball

theorem disk_convex : Convex ℝ disk := convex_ball _ _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A holomorphic time-dependent vector field, with estimates on the
product of the parameter disk and a closed ball about the initial value. -/
structure DiskPicard (F : ℂ → E → E) (x₀ : E) (R : ℝ) : Prop where
  nonneg : 0 ≤ R
  hol : ∀ z ∈ disk, ∀ x, ‖x - x₀‖ ≤ R → DifferentiableAt ℂ (Function.uncurry F) (z,x)
  bound : ∀ z ∈ disk, ∀ x, ‖x - x₀‖ ≤ R → ‖F z x‖ ≤ R/2
  lip : ∀ z ∈ disk, ∀ x y, ‖x - x₀‖ ≤ R → ‖y - x₀‖ ≤ R →
    ‖F z x - F z y‖ ≤ ‖x-y‖/4

structure DiskCurve (x₀ : E) (R : ℝ) (f : ℂ → E) : Prop where
  init : f 0 = x₀
  hol : DifferentiableOn ℂ f disk
  range : ∀ z ∈ disk, ‖f z - x₀‖ ≤ R

namespace DiskPicard

variable {F : ℂ → E → E} {x₀ : E} {R : ℝ} (H : DiskPicard F x₀ R)

abbrev Curve (x₀ : E) (R : ℝ) := {p : ℂ → E // DiskCurve x₀ R p}

def Next (F : ℂ → E → E) (p q : Curve x₀ R) : Prop :=
  ∀ z ∈ disk, HasDerivAt q.val (F z (p.val z)) z

include H

theorem contract {p q u v : Curve x₀ R} (hp : Next F p u) (hq : Next F q v)
    {b : ℝ} (hb : 0 ≤ b) (he : ∀ z ∈ disk, ‖p.val z - q.val z‖ ≤ b)
    {z : ℂ} (hz : z ∈ disk) : ‖u.val z - v.val z‖ ≤ b / 2 := by
  have hd (w : ℂ) (hw : w ∈ disk) :
      HasDerivAt (u.val - v.val) (F w (p.val w) - F w (q.val w)) w :=
    (hp w hw).sub (hq w hw)
  have hm := disk_convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun w hw => (hd w hw).hasDerivWithinAt)
    (C := b/4) (fun w hw => by
      have hu := H.lip w hw _ _ (p.property.range w hw) (q.property.range w hw)
      linarith [he w hw]) zero_in_disk hz
  simp only [Pi.sub_apply, u.property.init, v.property.init, sub_self, sub_zero] at hm
  nlinarith [disk_iff.mp hz]

variable [CompleteSpace E]

theorem exists_next (p : Curve x₀ R) : ∃ q : Curve x₀ R, Next F p q := by
  have hf : DifferentiableOn ℂ (fun z => F z (p.val z)) (ball (0:ℂ) 2) := by
    intro z hz
    have hg : DifferentiableAt ℂ (fun w => (w,p.val w)) z :=
      differentiableAt_id.prodMk (p.property.hol.differentiableAt (disk_open.mem_nhds hz))
    exact ((H.hol z hz _ (p.property.range z hz)).comp z hg).differentiableWithinAt
  obtain ⟨q,h0,hq⟩ := hf.isExactOn_ball.with_val_at 0 x₀
  have hD : DifferentiableOn ℂ q disk :=
    fun z hz => (hq z hz).differentiableAt.differentiableWithinAt
  have hR : ∀ z ∈ disk, ‖q z - x₀‖ ≤ R := by
    intro z hz
    have hm := disk_convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w hw => (hq w hw).hasDerivWithinAt)
      (fun w hw => H.bound w hw _ (p.property.range w hw)) zero_in_disk hz
    rw [h0, sub_zero] at hm
    nlinarith [disk_iff.mp hz, H.nonneg]
  exact ⟨⟨q,h0,hD,hR⟩, hq⟩

def advance (p : Curve x₀ R) : Curve x₀ R :=
  Classical.choose (H.exists_next p)

theorem advance_spec (p : Curve x₀ R) : Next F p (H.advance p) :=
  Classical.choose_spec (H.exists_next p)

def iter : ℕ → Curve x₀ R
  | 0 => ⟨fun _ => x₀, rfl, differentiableOn_const _, fun _ _ => by simpa using H.nonneg⟩
  | k+1 => H.advance (iter k)

theorem iter_bound (n m k : ℕ) (hn : k ≤ n) (hm : k ≤ m) :
    ∀ z ∈ disk, ‖(H.iter n).val z - (H.iter m).val z‖ ≤ 2*R*((1:ℝ)/2)^k := by
  induction k generalizing n m with
  | zero =>
    intro z hz
    have hu := (H.iter n).property.range z hz
    have hv := (H.iter m).property.range z hz
    rw [norm_sub_rev] at hv
    rw [pow_zero, mul_one]
    linarith [norm_sub_le_norm_sub_add_norm_sub ((H.iter n).val z) x₀ ((H.iter m).val z)]
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases m with
      | zero => omega
      | succ m =>
        intro z hz
        have hR := H.nonneg
        have h := H.contract (H.advance_spec (H.iter n)) (H.advance_spec (H.iter m))
          (b := 2*R*((1:ℝ)/2)^k) (by positivity) (ih n m (by omega) (by omega)) hz
        rw [iter, iter, pow_succ]
        linarith

theorem uniform_limit :
    ∃ p : Curve x₀ R, ∀ k : ℕ, ∀ z ∈ disk,
      ‖(H.iter k).val z - p.val z‖ ≤ 2*R*((1:ℝ)/2)^k := by
  have hc : Tendsto (fun _ : ℕ => 2*R) atTop (𝓝 (2*R)) := tendsto_const_nhds
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  have ht : Tendsto (fun n : ℕ => 2*R*((1:ℝ)/2)^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hc.mul hp
  have hpt : ∀ z : ℂ, ∃ a : E, z ∈ disk →
      Tendsto (fun n => (H.iter n).val z) atTop (𝓝 a) := by
    intro z
    by_cases hz : z ∈ disk
    · have hq : CauchySeq (fun n => (H.iter n).val z) := by
        apply cauchySeq_of_le_tendsto_0 _ _ ht
        intro n m k hn hm
        rw [dist_eq_norm]
        exact H.iter_bound n m k hn hm z hz
      obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete hq
      exact ⟨a, fun _ => ha⟩
    · exact ⟨x₀, fun h => (hz h).elim⟩
  choose f hf using hpt
  have huc : UniformCauchySeqOn (fun n => (H.iter n).val) atTop disk := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨k,hk⟩ := (ht.eventually (gt_mem_nhds hε)).exists
    refine ⟨k, fun n hn m hm z hz => ?_⟩
    rw [dist_eq_norm]
    exact (H.iter_bound n m k hn hm z hz).trans_lt hk
  have hlim : TendstoUniformlyOn (fun n => (H.iter n).val) f atTop disk :=
    huc.tendstoUniformlyOn_of_tendsto hf
  have hD : DifferentiableOn ℂ f disk :=
    hlim.tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun n => (H.iter n).property.hol) disk_open
  have h0 : f 0 = x₀ := by
    have hg : Tendsto (fun n => (H.iter n).val 0) atTop (𝓝 x₀) := by
      have hh : (fun n => (H.iter n).val 0) = (fun _ : ℕ => x₀) :=
        funext fun n => (H.iter n).property.init
      rw [hh]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique (hf 0 zero_in_disk) hg
  have hR : ∀ z ∈ disk, ‖f z - x₀‖ ≤ R := by
    intro z hz
    exact le_of_tendsto' (((hf z hz).sub tendsto_const_nhds).norm)
      (fun n => (H.iter n).property.range z hz)
  refine ⟨⟨f,h0,hD,hR⟩, ?_⟩
  intro k z hz
  have hconst : Tendsto (fun _ : ℕ => (H.iter k).val z) atTop
      (𝓝 ((H.iter k).val z)) := tendsto_const_nhds
  apply le_of_tendsto (hconst.sub (hf z hz)).norm
  exact eventually_atTop.2 ⟨k, fun m hm => H.iter_bound k m k le_rfl hm z hz⟩

/-- A holomorphic solution on the full open disk of radius two. -/
theorem exists_solution :
    ∃ p : ℂ → E, DiskCurve x₀ R p ∧ ∀ z ∈ disk, HasDerivAt p (F z (p z)) z := by
  obtain ⟨p,hp⟩ := H.uniform_limit
  refine ⟨(H.advance p).val, (H.advance p).property, ?_⟩
  intro z hz
  have hR := H.nonneg
  have hclose (k : ℕ) :
      ‖(H.advance p).val z - p.val z‖ ≤ 2*R*((1:ℝ)/2)^k := by
    have hu := H.contract (H.advance_spec (H.iter k)) (H.advance_spec p)
      (b := 2*R*((1:ℝ)/2)^k) (by positivity) (hp k) hz
    rw [norm_sub_rev] at hu
    have hv := hp (k+1) z hz
    rw [iter, pow_succ] at hv
    linarith [norm_sub_le_norm_sub_add_norm_sub
      ((H.advance p).val z) ((H.advance (H.iter k)).val z) (p.val z)]
  have hc : Tendsto (fun _ : ℕ => 2*R) atTop (𝓝 (2*R)) := tendsto_const_nhds
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  have he : ‖(H.advance p).val z - p.val z‖ ≤ 2*R*0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds (hc.mul ht) hclose
  rw [mul_zero] at he
  have heq := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm he (norm_nonneg _)))
  rw [heq]
  exact H.advance_spec p z hz

end DiskPicard

end Billiards.Optics
