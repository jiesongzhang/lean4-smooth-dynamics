import TheoremBBridge.CLLimit

/-!
# The center graph on the covering space

A single sequence records the relative trajectory in positive and
negative time. Its zeroth coordinate gives the center graph, and the
past-time estimate is the test for membership in a center-unstable leaf.
-/

open Filter Set
open scoped NNReal Topology BoundedContinuousFunction

namespace LedrappierYoung.StrongArc.Cone.Center
noncomputable section

variable {r : Fin 3 → ℝ} {ρ δ K : ℝ} {F : Coeff ≃ₜ Coeff}

def traj (F : Coeff ≃ₜ Coeff) (x : Coeff) (n : ℤ) : Coeff :=
  if 0 ≤ n then F^[n.toNat] x else F.symm^[n.natAbs] x

theorem traj_forward (F : Coeff ≃ₜ Coeff) (x : Coeff) (n : ℕ) :
    traj F x n = F^[n] x := by simp [traj]

theorem traj_back (F : Coeff ≃ₜ Coeff) (x : Coeff) (n : ℕ) :
    traj F x (-n) = F.symm^[n] x := by
  cases n with
  | zero => simp [traj]
  | succ n => rw [traj,ite_eq_right (by omega),Int.natAbs_neg,Int.natAbs_natCast]

theorem traj_zero (F : Coeff ≃ₜ Coeff) (x : Coeff) : traj F x 0 = x := by simp [traj]

theorem traj_next (F : Coeff ≃ₜ Coeff) (x : Coeff) (n : ℤ) :
    F (traj F x n) = traj F x (n+1) := by
  rcases le_or_gt 0 n with hn | hn
  · lift n to ℕ using hn
    rw [traj_forward,← Nat.cast_succ,traj_forward,Function.iterate_succ_apply']
  obtain ⟨m,rfl⟩ : ∃ m : ℕ, n = -((m+1 : ℕ) : ℤ) := ⟨n.natAbs-1, by omega⟩
  rw [show -((m+1 : ℕ) : ℤ) + 1 = -m by omega,traj_back,traj_back,
    Function.iterate_succ_apply',F.apply_symm_apply]

theorem traj_continuous (F : Coeff ≃ₜ Coeff) (n : ℤ) :
    Continuous fun x => traj F x n := by
  unfold traj
  by_cases hn : 0 ≤ n
  · simp only [ite_eq_left hn]
    exact F.continuous.iterate _
  simp only [ite_eq_right hn]
  exact F.symm.continuous.iterate _

theorem traj_unique {Y : ℤ → Coeff} (h : ∀ n, F (Y n) = Y (n+1)) (n : ℤ) :
    Y n = traj F (Y 0) n := by
  induction n using Int.induction_on with
  | zero => rw [traj_zero]
  | succ m ih => rw [← h,ih,traj_next]
  | pred m ih =>
    apply F.injective
    rw [h,traj_next,sub_add_cancel,ih]

def scale (ρ : ℝ) (n : ℤ) := (ρ^n.natAbs)⁻¹

theorem scale_pos (h : 0 < ρ) (n : ℤ) : 0 < scale ρ n := by unfold scale; positivity

theorem scale_next (h : 0 < ρ) (n : ℤ) :
    scale ρ n * ratio ρ n = scale ρ (n+1) := by
  unfold scale ratio
  split
  · rw [show n.natAbs = (n+1).natAbs + 1 by omega,pow_succ,mul_inv,mul_assoc,
      inv_mul_cancel₀ h.ne',mul_one]
  rw [show (n+1).natAbs = n.natAbs + 1 by omega,pow_succ,mul_inv]

def expansion (F : Coeff ≃ₜ Coeff) (x : Coeff) (d : ℤ → ℝ) (n : ℤ) (v : Coeff) :=
  (d n)⁻¹ • (F (traj F x n + d n • v) - F (traj F x n))

/-- Row error bound on all chords of the map in the eigenbasis. -/
def Chords (F : Coeff ≃ₜ Coeff) (r : Fin 3 → ℝ) (δ : ℝ) : Prop :=
  ∀ v w i, |F v i - F w i - r i * (v i - w i)| ≤ δ * ‖v-w‖

variable (G : Gap r ρ δ K) (H : Chords F r δ)

include H in
theorem expansion_rows (x : Coeff) {d : ℤ → ℝ} (hd : ∀ n, d n ≠ 0) :
    Rows (expansion F x d) r δ := by
  refine ⟨by simp [expansion],?_⟩
  intro n v w i
  let y := traj F x n
  have h := H (y + d n • v) (y + d n • w) i
  rw [add_sub_add_left_eq_sub,← smul_sub,norm_smul,Real.norm_eq_abs,
    Pi.add_apply,Pi.add_apply,add_sub_add_left_eq_sub,Pi.smul_apply,Pi.smul_apply,
    smul_eq_mul,smul_eq_mul,← mul_sub] at h
  have hv (a : ℝ) : (d n)⁻¹ * a - r i * (v i - w i) =
      (d n)⁻¹ * (a - r i * (d n * (v i - w i))) := by
    field_simp [hd n]
  simp only [expansion,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,← mul_sub,
    sub_sub_sub_cancel_right]
  rw [hv,abs_mul,abs_inv]
  exact (inv_mul_le_iff₀ (abs_pos.mpr (hd n))).mpr (h.trans_eq (by ring))

include G H in
theorem expansion_bounds (x : Coeff) : Rows (expansion F x (scale ρ)) r δ :=
  expansion_rows H x fun n => (scale_pos G.rate n).ne'

def graph (G : Gap r ρ δ K) (H : Chords F r δ) (x : Coeff) (s : ℝ) : Coeff :=
  x + orbit G (expansion_bounds G H x) s 0

include G H

theorem graph_zero (x : Coeff) : graph G H x 0 = x := by
  rw [graph,orbit_zero]
  exact add_zero x

theorem graph_height (x : Coeff) (s : ℝ) : graph G H x s 1 = x 1 + s := by
  rw [graph,Pi.add_apply,orbit_height]

theorem graph_continuous : Continuous fun q : Coeff × ℝ => graph G H q.1 q.2 := by
  rw [continuous_iff_continuousAt]
  intro q
  apply continuousAt_fst.add
  apply orbit_tendsto G (fun p : Coeff × ℝ => expansion_bounds G H p.1)
    (expansion_bounds G H q.1) _ continuousAt_snd
  intro n v
  have h : Continuous (fun p : Coeff × ℝ => expansion F p.1 (scale ρ) n v) := by
    have ht := (traj_continuous F n).comp (continuous_fst (Y := ℝ))
    exact (continuous_const (y := (scale ρ n)⁻¹)).smul ((F.continuous.comp (ht.add (continuous_const (y := scale ρ n • v)))).sub
      (F.continuous.comp ht))
  exact h.continuousAt

theorem trajectory (x : Coeff) (s : ℝ) (n : ℤ) :
    traj F x n + scale ρ n • orbit G (expansion_bounds G H x) s n =
      traj F (graph G H x s) n := by
  let u := orbit G (expansion_bounds G H x) s
  let Y (m : ℤ) := traj F x m + scale ρ m • u m
  have he (m : ℤ) : F (Y m) = Y (m+1) := by
    have hh := orbit_rec G (expansion_bounds G H x) s m
    change expansion F x (scale ρ) m (u m) = ratio ρ m • u (m+1) at hh
    have hc := congrArg (fun a : Coeff => scale ρ m • a) hh
    simp only [expansion,smul_inv_smul₀ (scale_pos G.rate m).ne',smul_smul,
      scale_next G.rate,traj_next] at hc
    exact sub_eq_iff_eq_add'.mp hc
  have hh : Y 0 = graph G H x s := by
    simp only [Y,traj_zero,scale,Int.natAbs_zero,pow_zero,inv_one,one_smul]
    rfl
  exact (traj_unique he n).trans (by rw [hh])

theorem graph_bound (x : Coeff) (s : ℝ) (n : ℤ) :
    ρ^n.natAbs * ‖traj F (graph G H x s) n - traj F x n‖ ≤ |s| := by
  rw [← trajectory G H,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
    abs_of_pos (scale_pos G.rate n),scale,← mul_assoc,
    mul_inv_cancel₀ (pow_pos G.rate _).ne',one_mul]
  exact orbit_norm G _ _ _

theorem graph_past (x : Coeff) (s : ℝ) (n : ℕ) :
    ρ^n * ‖F.symm^[n] (graph G H x s) - F.symm^[n] x‖ ≤ |s| := by
  have h := graph_bound G H x s (-n)
  simpa only [traj_back,Int.natAbs_neg,Int.natAbs_natCast] using h

theorem graph_future (x : Coeff) (s : ℝ) (n : ℕ) :
    ρ^n * ‖F^[n] (graph G H x s) - F^[n] x‖ ≤ |s| := by
  have h := graph_bound G H x s n
  simpa only [traj_forward,Int.natAbs_natCast] using h

end
end LedrappierYoung.StrongArc.Cone.Center
