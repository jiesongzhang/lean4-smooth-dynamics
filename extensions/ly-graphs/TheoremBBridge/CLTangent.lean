import TheoremBBridge.CLSecant

/-!
# The prescribed invariant center field is the tangent of the graph

A normalized center vector has a bounded rescaled trajectory in both
time directions. The affine constraint and uniqueness identify it with
the zeroth value of the derivative of the graph.
-/

open Filter Set
open scoped NNReal Topology BoundedContinuousFunction

namespace LedrappierYoung.StrongArc.Cone.Center
noncomputable section

variable {r : Fin 3 → ℝ} {ρ δ γ K : ℝ} {F : Coeff ≃ₜ Coeff} {p : Coeff → Coeff}

theorem scalar_trajectory (G : Gap r ρ δ K) (c : ℤ → ℝ)
    (hc : ∀ n, abs (1 - |c n|) ≤ δ) :
    ∃ k : ℤ → ℝ, k 0 = 1 ∧ (∀ n, |k n| ≤ 1) ∧
      ∀ n, k n * c n = ratio ρ n * k (n+1) := by
  let d (j : ℕ) := ρ * c j
  let e (j : ℕ) := ρ / c (-(j : ℤ)-1)
  have hb (n : ℤ) : ρ ≤ |c n| := by linarith [(abs_le.mp (hc n)).2,G.mid,G.small]
  have hd (j) : |d j| ≤ 1 := by
    rw [show d j = ρ * c j from rfl,abs_mul,abs_of_pos G.rate]
    have h : |c j| ≤ 1+δ := by linarith [(abs_le.mp (hc j)).1]
    exact (mul_le_mul_of_nonneg_left h G.rate.le).trans
      (by nlinarith [G.shrink,G.error,G.mid,G.small])
  have he (j) : |e j| ≤ 1 := by
    rw [show e j = ρ / c (-(j : ℤ)-1) from rfl,abs_div,abs_of_pos G.rate]
    exact (div_le_one (G.rate.trans_le (hb _))).mpr (hb _)
  let k (n : ℤ) := if 0 ≤ n then ∏ j ∈ Finset.range n.toNat, d j
    else ∏ j ∈ Finset.range n.natAbs, e j
  have kp (m : ℕ) : k m = ∏ j ∈ Finset.range m, d j := by simp [k]
  have kn (m : ℕ) : k (-m) = ∏ j ∈ Finset.range m, e j := by
    cases m with
    | zero => simp [k]
    | succ m => unfold k; rw [ite_eq_right (by omega),Int.natAbs_neg,Int.natAbs_natCast]
  have hk (g : ℕ → ℝ) (hg : ∀ j, |g j| ≤ 1) (m : ℕ) :
      |∏ j ∈ Finset.range m, g j| ≤ 1 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ,abs_mul]
      exact (mul_le_mul ih (hg m) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  refine ⟨k,by simp [k],fun n => ?_,fun n => ?_⟩
  · unfold k
    split
    · exact hk d hd _
    exact hk e he _
  rcases le_or_gt 0 n with hn | hn
  · lift n to ℕ using hn
    rw [ratio,ite_eq_right (by omega),kp,← Nat.cast_succ,kp,Finset.prod_range_succ]
    unfold d
    field_simp [G.rate.ne']
  obtain ⟨m,rfl⟩ : ∃ m : ℕ, n = -((m+1 : ℕ) : ℤ) := ⟨n.natAbs-1,by omega⟩
  rw [ratio,ite_eq_left hn,show -((m+1 : ℕ) : ℤ) + 1 = -m by omega,kn,kn,
    Finset.prod_range_succ,show -((m+1 : ℕ) : ℤ) = -(m:ℤ)-1 by omega]
  have hne := abs_pos.mp (G.rate.trans_le (hb (-(m : ℤ)-1)))
  rw [mul_assoc,show e m = ρ / c (-(m : ℤ)-1) from rfl,div_mul_cancel₀ _ hne,mul_comm]

variable (G : Gap r ρ δ K) (N : Narrow (fderiv ℝ F) r δ γ)
    (P : Line F.toEquiv (fderiv ℝ F) 1 p)

include N in
theorem linear_rows (x : Coeff) : Rows (linear F x) r δ := by
  refine ⟨fun n => map_zero _,?_⟩
  intro n v w i
  have h := N.rows (traj F x n) (v-w) i
  rw [map_sub,Pi.sub_apply,Pi.sub_apply] at h
  exact h

include G N P in
theorem tangent_eq (x : Coeff) : orbit G (linear_rows N x) 1 0 = p x := by
  let c (n : ℤ) := fderiv ℝ F (traj F x n) (p (traj F x n)) 1
  have hc (n : ℤ) : abs (1 - |c n|) ≤ δ := by
    have h := abs_delta (N.pivot P (traj F x n))
    rw [G.center] at h
    exact h
  obtain ⟨k,hk,hb,he⟩ := scalar_trajectory G c hc
  have hnorm (n : ℤ) : ‖k n • p (traj F x n)‖ ≤ 1 := by
    rw [norm_smul,P.norm,mul_one,Real.norm_eq_abs]
    exact hb n
  let v := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete _ _ hnorm
  have hv (n : ℤ) : v n = k n • p (traj F x n) := rfl
  have hh : v = orbit G (linear_rows N x) 1 := by
    refine orbit_unique G _ ?_ ?_
    · rw [hv,hk,one_smul,P.axis]
    intro n
    have hp : fderiv ℝ F (traj F x n) (p (traj F x n)) = c n • p (F (traj F x n)) :=
      P.eq _
    rw [linear,hv,hv,map_smul,hp,traj_next,smul_smul,smul_smul,he]
  rw [← hh,hv,hk,one_smul,traj_zero]

end
end LedrappierYoung.StrongArc.Cone.Center
