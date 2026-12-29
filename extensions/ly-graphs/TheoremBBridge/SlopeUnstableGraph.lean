import TheoremBBridge.SlopeUnstableTangent

/-! The strong unstable graph on the universal covering space in
eigenbasis coordinates. Its image is characterized by bounded weighted
backward difference; its parameter is the last coordinate difference. -/

open MeasureTheory Filter Set
open scoped NNReal Topology BoundedContinuousFunction

namespace LedrappierYoung.StrongArc.Cone.Backward

noncomputable section

variable {B : ℕ → Coeff → Coeff} {ρ a K s t : ℝ}

def diff (F : Coeff ≃ₜ Coeff) (_ : ℕ) (v : Coeff) := F v - F 0

variable {F : Coeff ≃ₜ Coeff} (H : Bounds (diff F) ρ a K)

def expansion (F : Coeff ≃ₜ Coeff) (ρ : ℝ) (x : Coeff) :=
  sec (diff F) (fun n => F.symm^[n+1] x) (fun n => (ρ^(n+1))⁻¹)

include H in
theorem expansion_bounds (x : Coeff) : Bounds (expansion F ρ x) ρ a K := by
  have hp := rho_pos H
  exact bounds_sec H _ (fun _ => by positivity)

def graph (H : Bounds (diff F) ρ a K) (x : Coeff) (s : ℝ) : Coeff :=
  x + orbit (expansion_bounds H x) s 0

variable {x y : Coeff}

include H

theorem graph_height (x : Coeff) (s : ℝ) : graph H x s 2 = x 2 + s := by
  rw [graph,Pi.add_apply,orbit_height]

theorem graph_zero (x : Coeff) : graph H x 0 = x := by
  rw [graph,orbit_zero]
  exact add_zero x

theorem graph_lip (x : Coeff) (s t : ℝ) : ‖graph H x s - graph H x t‖ ≤ |s-t| := by
  rw [graph,graph,add_sub_add_left_eq_sub]
  exact ((orbit (expansion_bounds H x) s - orbit (expansion_bounds H x) t).norm_coe_le_norm 0).trans (orbit_lip _ s t)


theorem graph_continuous : Continuous fun q : Coeff × ℝ => graph H q.1 q.2 := by
  rw [continuous_iff_continuousAt]
  intro q
  apply continuousAt_fst.add
  apply orbit_tendsto (fun p : Coeff × ℝ => expansion_bounds H p.1)
    (expansion_bounds H q.1) _ continuousAt_snd
  intro n v
  have h : Continuous (fun p : Coeff × ℝ => expansion F ρ p.1 n v) := by
    have hf := F.symm.continuous.iterate (n+1)
    simp only [expansion,sec,diff]
    fun_prop
  exact h.continuousAt

theorem graph_trajectory (x : Coeff) (s : ℝ) (n : ℕ) :
    ρ^n • (F.symm^[n] (graph H x s) - F.symm^[n] x) =
      orbit (expansion_bounds H x) s n := by
  have hp := rho_pos H
  let u := orbit (expansion_bounds H x) s
  induction n with
  | zero => simp [graph]
  | succ n ih =>
    have ht := orbit_rec (expansion_bounds H x) s n
    change expansion F ρ x n (u (n+1)) = ρ • u n at ht
    simp only [expansion,sec,diff,inv_inv,sub_sub_sub_cancel_right] at ht
    change _ = u n at ih
    rw [← ih,smul_smul,← pow_succ'] at ht
    have hne : ρ^(n+1) ≠ 0 := by positivity
    have he := smul_right_injective Coeff hne ht
    have h0 : F (F.symm^[n+1] x) = F.symm^[n] x := by
      rw [Function.iterate_succ_apply',F.apply_symm_apply]
    rw [h0,sub_left_inj] at he
    have hh := F.symm_apply_eq.mpr he.symm
    rw [Function.iterate_succ_apply' F.symm n (graph H x s),hh,add_sub_cancel_left,
      smul_inv_smul₀ hne]

theorem graph_bound (x : Coeff) (s : ℝ) (n : ℕ) :
    ρ^n * ‖F.symm^[n] (graph H x s) - F.symm^[n] x‖ ≤ |s| := by
  have h := orbit_norm (expansion_bounds H x) s n
  rw [← graph_trajectory,norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (rho_pos H).le _)] at h
  exact h

theorem graph_unique {M : ℝ}
    (hm : ∀ n : ℕ, ρ^n * ‖F.symm^[n] y - F.symm^[n] x‖ ≤ M) :
    y = graph H x (y 2 - x 2) := by
  let v : Seq := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun n => ρ^n • (F.symm^[n] y - F.symm^[n] x)) M (fun n => by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (rho_pos H).le _)]
      exact hm n)
  have hv (n : ℕ) : v n = ρ^n • (F.symm^[n] y - F.symm^[n] x) := rfl
  have he : v = orbit (expansion_bounds H x) (y 2 - x 2) := by
    refine orbit_unique _ ?_ ?_
    · simp [hv]
    intro n
    have hp := rho_pos H
    have hne : ρ^(n+1) ≠ 0 := by positivity
    simp only [expansion,sec,diff,inv_inv,sub_sub_sub_cancel_right,hv,
      inv_smul_smul₀ hne,add_sub_cancel,Function.iterate_succ_apply',F.apply_symm_apply]
    rw [smul_smul,pow_succ']
  rw [graph,← he,hv,pow_zero,one_smul]
  exact (add_sub_cancel _ _).symm

theorem graph_norm (x : Coeff) (s t : ℝ) : ‖graph H x s - graph H x t‖ = |s-t| := by
  refine (graph_lip H x s t).antisymm ?_
  simpa [Pi.sub_apply,graph_height] using coeff_le (graph H x s - graph H x t) 2

theorem graph_recenter (x : Coeff) (s t : ℝ) :
    graph H x (s+t) = graph H (graph H x s) t := by
  have hd (n : ℕ) : ρ^n * ‖F.symm^[n] (graph H x (s+t)) - F.symm^[n] (graph H x s)‖ ≤
      |s+t| + |s| := by
    refine (mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub _
      (F.symm^[n] x) _) (pow_nonneg (rho_pos H).le _)).trans ?_
    rw [mul_add,norm_sub_rev (F.symm^[n] x)]
    exact add_le_add (graph_bound H _ _ _) (graph_bound H _ _ _)
  have h := graph_unique H hd
  rw [graph_height,graph_height,← add_assoc,add_sub_cancel_left] at h
  exact h

theorem graph_back (x : Coeff) (s : ℝ) :
    ∃ t : ℝ, |t| ≤ |s| / ρ ∧ F.symm (graph H x s) = graph H (F.symm x) t := by
  have hh (n : ℕ) : ρ^n * ‖F.symm^[n] (F.symm (graph H x s)) - F.symm^[n] (F.symm x)‖ ≤ |s| / ρ := by
    rw [le_div_iff₀ (rho_pos H),mul_right_comm,← pow_succ]
    exact graph_bound H x s (n+1)
  refine ⟨_,?_,graph_unique H hh⟩
  have h := hh 0
  rw [pow_zero,one_mul] at h
  exact (coeff_le (F.symm (graph H x s) - F.symm x) 2).trans h

end
end LedrappierYoung.StrongArc.Cone.Backward
