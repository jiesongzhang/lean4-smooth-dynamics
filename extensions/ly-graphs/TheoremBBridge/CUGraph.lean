import TheoremBBridge.CULimit
import TheoremBBridge.SlopeUnstableGraph

/-! The center-unstable graph on the cover is exactly the locus of points
with bounded weighted backward separation. Since this condition is
transitive the global graph can be based at any of its points. -/

open Filter Set
open scoped NNReal Topology BoundedContinuousFunction

namespace LedrappierYoung.StrongArc.Cone.CU

noncomputable section

open Backward (Seq sec expansion diff)

variable {B : ℕ → Coeff → Coeff} {r : Fin 3 → ℝ} {ρ K : ℝ}

theorem bounds_sec (H : Bounds B ρ r K) (u : ℕ → Coeff) {d : ℕ → ℝ}
    (hd : ∀ n, d n ≠ 0) : Bounds (sec B u d) ρ r K := by
  refine ⟨H.rate,H.margin,H.pos,H.small,by simp [sec],?_,?_⟩
  · intro n v w
    have h := H.slow n (u n + d n • v) (u n + d n • w)
    rw [add_sub_add_left_eq_sub,← smul_sub,norm_smul,Real.norm_eq_abs] at h
    simp only [sec,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,← mul_sub,sub_sub_sub_cancel_right,
      abs_mul,abs_inv]
    exact (inv_mul_le_iff₀ (abs_pos.mpr (hd n))).mpr (h.trans_eq (by ring))
  intro n v w i hi
  have h := H.error n (u n + d n • v) (u n + d n • w) i hi
  rw [add_sub_add_left_eq_sub,← smul_sub,norm_smul,Real.norm_eq_abs] at h
  let J (p : Coeff) := B n (u n + d n • p) i - r i * (u n + d n • p) i
  have e (p : Coeff) : sec B u d n p i - r i * p i =
      (d n)⁻¹ * (J p - (B n (u n) i - r i * u n i)) := by
    simp only [sec,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul,J]
    field_simp [hd n]
    ring
  rw [e,e,← mul_sub,sub_sub_sub_cancel_right,abs_mul,abs_inv]
  exact (inv_mul_le_iff₀ (abs_pos.mpr (hd n))).mpr (h.trans_eq (by ring))

variable {F : Coeff ≃ₜ Coeff} (H : Bounds (diff F) ρ r K)

include H in
theorem expansion_bounds (x : Coeff) : Bounds (expansion F ρ x) ρ r K := by
  have hp := H.rate
  exact bounds_sec H _ (fun _ => by positivity)

def graph (H : Bounds (diff F) ρ r K) (x : Coeff) (s : ℝ × ℝ) : Coeff :=
  x + orbit (expansion_bounds H x) s 0

variable {x y : Coeff}

include H

theorem graph_axes (x : Coeff) (s : ℝ × ℝ) : axes (graph H x s) = axes x + s := by
  rw [graph,map_add,orbit_axes]

theorem graph_zero (x : Coeff) : graph H x 0 = x := by
  rw [graph,orbit_zero]
  exact add_zero x

theorem graph_lip (x : Coeff) (s t : ℝ × ℝ) : ‖graph H x s - graph H x t‖ ≤ ‖s-t‖ := by
  rw [graph,graph,add_sub_add_left_eq_sub]
  exact ((orbit (expansion_bounds H x) s - orbit (expansion_bounds H x) t).norm_coe_le_norm 0).trans (orbit_lip _ s t)


theorem graph_continuous : Continuous fun q : Coeff × (ℝ × ℝ) => graph H q.1 q.2 := by
  rw [continuous_iff_continuousAt]
  intro q
  apply continuousAt_fst.add
  apply orbit_tendsto (fun p : Coeff × (ℝ × ℝ) => expansion_bounds H p.1)
    (expansion_bounds H q.1) _ continuousAt_snd
  intro n v
  have h : Continuous (fun p : Coeff × (ℝ × ℝ) => expansion F ρ p.1 n v) := by
    have hf := F.symm.continuous.iterate (n+1)
    simp only [expansion,sec,diff]
    fun_prop
  exact h.continuousAt

theorem graph_trajectory (x : Coeff) (s : ℝ × ℝ) (n : ℕ) :
    ρ^n • (F.symm^[n] (graph H x s) - F.symm^[n] x) =
      orbit (expansion_bounds H x) s n := by
  have hp := H.rate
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

theorem graph_bound (x : Coeff) (s : ℝ × ℝ) (n : ℕ) :
    ρ^n * ‖F.symm^[n] (graph H x s) - F.symm^[n] x‖ ≤ ‖s‖ := by
  have h := orbit_norm (expansion_bounds H x) s n
  rw [← graph_trajectory,norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg H.rate.le _)] at h
  exact h

theorem graph_unique {M : ℝ}
    (hm : ∀ n : ℕ, ρ^n * ‖F.symm^[n] y - F.symm^[n] x‖ ≤ M) :
    y = graph H x (axes y - axes x) := by
  let v : Seq := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun n => ρ^n • (F.symm^[n] y - F.symm^[n] x)) M (fun n => by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg H.rate.le _)]
      exact hm n)
  have hv (n : ℕ) : v n = ρ^n • (F.symm^[n] y - F.symm^[n] x) := rfl
  have he : v = orbit (expansion_bounds H x) (axes y - axes x) := by
    refine orbit_unique _ ?_ ?_
    · simp [hv]
    intro n
    have hp := H.rate
    have hne : ρ^(n+1) ≠ 0 := by positivity
    simp only [expansion,sec,diff,inv_inv,sub_sub_sub_cancel_right,hv,
      inv_smul_smul₀ hne,add_sub_cancel,Function.iterate_succ_apply',F.apply_symm_apply]
    rw [smul_smul,pow_succ']
  rw [graph,← he,hv,pow_zero,one_smul]
  exact (add_sub_cancel _ _).symm

theorem graph_recenter (x : Coeff) (s t : ℝ × ℝ) :
    graph H x (s+t) = graph H (graph H x s) t := by
  have hd (n : ℕ) : ρ^n * ‖F.symm^[n] (graph H x (s+t)) - F.symm^[n] (graph H x s)‖ ≤
      ‖s+t‖ + ‖s‖ := by
    refine (mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub _
      (F.symm^[n] x) _) (pow_nonneg H.rate.le _)).trans ?_
    rw [mul_add,norm_sub_rev (F.symm^[n] x)]
    exact add_le_add (graph_bound H _ _ _) (graph_bound H _ _ _)
  have h := graph_unique H hd
  rw [graph_axes,graph_axes,← add_assoc,add_sub_cancel_left] at h
  exact h

end
end LedrappierYoung.StrongArc.Cone.CU
