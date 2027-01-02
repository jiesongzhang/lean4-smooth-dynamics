module

public import Billiards.Surface

/-!
# The oval defined by a regular level set

The outward unit normal comes from the gradient. Strict convexity and the
normal inequality are consequences of positivity along all affine lines.
-/

@[expose] public section
noncomputable section
namespace Billiards.Rounding
open Set InnerProductSpace Optics
open scoped ContDiff InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : E → ℝ}

def domain (F : E → ℝ) := {p | F p ≤ 1}

namespace Positive
variable (h : Positive F)
include h

theorem closed : IsClosed (domain F) := isClosed_le h.smooth.continuous continuous_const

theorem inner_mem {p : E} (hp : F p < 1) : p ∈ interior (domain F) :=
  mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
    ((isOpen_lt h.smooth.continuous (continuous_const (y := (1:ℝ)))).mem_nhds hp)
    (fun _ hy ↦ le_of_lt hy))

theorem boundary {p : E} (hp : p ∈ frontier (domain F)) : F p = 1 :=
  le_antisymm (show p ∈ domain F from h.closed.closure_subset hp.1)
    (le_of_not_gt fun he ↦ hp.2 (h.inner_mem he))

theorem strict : StrictConvex ℝ (domain F) := by
  intro p hp q hq hne a b ha hb he
  let z := a • p + b • q
  have hz : a • (p-z) + b • (q-z) = (0:E) := by
    rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,he,one_smul]
    exact sub_self z
  have hz₁ : p ≠ z := by
    intro e
    rw [e,sub_self,smul_zero,zero_add] at hz
    exact hne (e.trans (sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left hb.ne')).symm)
  have hz₂ : q ≠ z := by
    intro e
    rw [e,sub_self,smul_zero,add_zero] at hz
    exact hne ((sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left ha.ne')).trans e.symm)
  have eq : a * fderiv ℝ F z (p-z) + b * fderiv ℝ F z (q-z) = 0 := by
    simpa only [map_add,map_smul,smul_eq_mul,map_zero] using
      congrArg (fderiv ℝ F z) hz
  have hp' : F p ≤ 1 := hp
  have hq' : F q ≤ 1 := hq
  have h₁ := mul_lt_mul_of_pos_left (h.strict_support hz₁) ha
  have h₂ := mul_lt_mul_of_pos_left (h.strict_support hz₂) hb
  apply h.inner_mem
  change F z < 1
  nlinarith [mul_le_mul_of_nonneg_left hp' ha.le,mul_le_mul_of_nonneg_left hq' hb.le,
    congrArg (fun t ↦ t * F z) he]

theorem compact [ProperSpace E] {R : ℝ} (hr : ∀ x, F x ≤ 1 → ‖x‖ ≤ R) :
    IsCompact (domain F) := by
  refine (isCompact_closedBall (0:E) R).of_isClosed_subset h.closed ?_
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  exact hr _ hx

variable [CompleteSpace E]

theorem regular (h₀ : F 0 < 1) {p : E} (hp : F p = 1) : gradient F p ≠ 0 := by
  have hn : (0:E) ≠ p := fun e ↦ h₀.ne (e ▸ hp)
  have hc := h.strict_support hn
  rw [← inner_gradient_left,hp] at hc
  intro he
  rw [he,inner_zero_left] at hc
  linarith

theorem frontier_mem (h₀ : F 0 < 1) {p : E} (hp : F p = 1) : p ∈ frontier (domain F) := by
  refine ⟨subset_closure (show p ∈ domain F from hp.le),?_⟩
  intro hi
  have hm : IsLocalMax F p :=
    Filter.mem_of_superset (mem_interior_iff_mem_nhds.mp hi) fun _ hy ↦
      le_trans (show _ ≤ 1 from hy) hp.ge
  apply h.regular h₀ hp
  rw [gradient,hm.fderiv_eq_zero,map_zero]

theorem grad_cont : Continuous (gradient F) :=
  (toDual ℝ E).symm.continuous.comp (h.smooth.continuous_fderiv (by simp))

theorem normal_cont (h₀ : F 0 < 1) :
    ContinuousOn (fun p ↦ dir (gradient F p)) (frontier (domain F)) := by
  intro p hp
  have hn := norm_ne_zero_iff.mpr (h.regular h₀ (h.boundary hp))
  exact ((h.grad_cont.continuousAt.norm.inv₀ hn).smul h.grad_cont.continuousAt).continuousWithinAt

theorem normal_ineq {p : E} (hp : p ∈ frontier (domain F)) {q : E} (hq : q ∈ domain F) :
    ⟪q-p,dir (gradient F p)⟫_ℝ ≤ 0 := by
  by_cases he : q = p
  · simp [he]
  rw [dir,real_inner_smul_right,real_inner_comm,inner_gradient_left]
  refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
  exact (h.strict_support he).le.trans (sub_nonpos.mpr ((show F q ≤ 1 from hq).trans_eq
    (h.boundary hp).symm))

def oval (h : Positive F) (hc : IsCompact (domain F)) (h₀ : F 0 < 1) : Entropy.Oval E where
  body := domain F
  compact := hc
  strict := h.strict
  normal p := dir (gradient F p)
  continuous := h.normal_cont h₀
  unit _ hp := norm_dir (norm_pos_iff.mpr (h.regular h₀ (h.boundary hp)))
  support _ hp _ hq := h.normal_ineq hp hq

end Positive

def RegularOval [CompleteSpace E] (O : Entropy.Oval E) : Prop :=
  ∃ F : E → ℝ, Positive F ∧ F 0 < 1 ∧ O.body = domain F ∧
    (∀ x, x ∈ frontier O.body ↔ F x = 1) ∧
    (∀ x ∈ frontier O.body, gradient F x ≠ 0) ∧
    (∀ x ∈ frontier O.body, O.normal x = dir (gradient F x))

end Billiards.Rounding
