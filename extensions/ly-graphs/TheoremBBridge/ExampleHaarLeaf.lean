import TheoremBBridge.ExampleHaarTube

/-!
# Expanding line coordinates on backward tubes

The parameter is unique even for long segments that wrap around the
torus. Dropping a fixed initial segment of the past gives a uniform
parameter bound depending only on the radius and the cut.
-/

open Filter Set Real MeasureTheory
open scoped Topology

namespace InvariantGraphs.ExampleCat
noncomputable section

variable {x y : X} {t R u v : ℝ}

theorem inverse_E_iterate (n : ℕ) (x : X) (u : ℝ) :
    T.symm^[n] (E u x) = E (u * exp (-log lam * n)) (T.symm^[n] x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    apply T.injective
    rw [T.apply_symm_apply, T_E, T.apply_symm_apply, Nat.cast_succ, mul_add, mul_one,
      exp_add, exp_neg (log lam), exp_log (zero_lt_one.trans one_lt_lam)]
    have hl : lam ≠ 0 := (zero_lt_one.trans one_lt_lam).ne'
    congr 1
    field_simp

theorem line_distance (x : X) (u : ℝ) (n : ℕ) (h : |u| * exp (-log lam * n) ≤ 1) :
    dist (T.symm^[n] x) (T.symm^[n] (E u x)) = (|u| / 2) * exp (-log lam * n) := by
  have h' : |u * exp (-log lam * n)| ≤ 1 := by
    rw [abs_mul, abs_of_pos (exp_pos _)]
    exact h
  rw [inverse_E_iterate,dist_comm,local_distance h',abs_mul, abs_of_pos (exp_pos _)]
  ring

private theorem decay (ht : 0 < t) (R : ℝ) :
    Tendsto (fun n : ℕ => R * exp (-t * n)) atTop (𝓝 0) := by
  have he := (Real.summable_exp_nat_mul_of_ge (neg_neg_of_pos ht)
    (fun _ => le_rfl)).tendsto_atTop_zero
  simpa using he.const_mul R

theorem injective_E (x : X) : Function.Injective (fun u => E u x) := by
  intro u v he
  have h : E (u-v) (E v x) = E v x := by rw [E_add, sub_add_cancel]; exact he
  obtain ⟨n,hn⟩ := ((decay (log_pos one_lt_lam) |u-v|).eventually
    (ge_mem_nhds (by norm_num : (0:ℝ) < 1))).exists
  have hd := line_distance (E v x) _ n hn
  rw [h,dist_self] at hd
  have ha := (mul_eq_zero.mp hd.symm).resolve_right (exp_pos _).ne'
  exact sub_eq_zero.mp (abs_eq_zero.mp ((div_eq_zero_iff.mp ha).resolve_right (by norm_num)))

theorem line_fast (ht : t < log lam) (x : X) (u : ℝ) : E u x ∈ FastLeaf T t x := by
  refine ⟨log lam,ht,|u|/2,by positivity,?_⟩
  filter_upwards [(decay (log_pos one_lt_lam) |u|).eventually
    (ge_mem_nhds (by norm_num : (0:ℝ) < 1))] with n hn using (line_distance x u n hn).le

theorem line_tube (ht : t < log lam) (h : |u| ≤ 1) (hu : |u|/2 ≤ R) (x : X) :
    E u x ∈ Tube T t R x := by
  intro n
  have e : exp (-log lam * n) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (log_pos one_lt_lam).le) (Nat.cast_nonneg _))
  rw [line_distance x u n ((mul_le_of_le_one_right (abs_nonneg u) e).trans h)]
  exact mul_le_mul hu (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg ht.le) (Nat.cast_nonneg _))) (exp_pos _).le
    ((by positivity : 0 ≤ |u|/2).trans hu)

theorem tube_parameters (ht : 0 < t) (R : ℝ) :
    ∃ B : ℝ, ∀ x y : X, y ∈ Tube T t R x → ∃ u : ℝ, E u x = y ∧ |u| ≤ B := by
  obtain ⟨n,hn⟩ := ((decay ht R).eventually (ge_mem_nhds
    (by norm_num : (0:ℝ) < 1/10))).exists
  refine ⟨(2 * (R * exp (-t*n))) / exp (-log lam*n),fun x y hy => ?_⟩
  have h := tube_tail hy n
  have hc (i : ℕ) : dist (T.symm^[i] (T.symm^[n] x)) (T.symm^[i] (T.symm^[n] y)) ≤ 1/10 := by
    refine (h i).trans ((mul_le_mul_of_nonneg_right hn (exp_pos _).le).trans ?_)
    exact mul_le_of_le_one_right (by norm_num)
      (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le)
        (Nat.cast_nonneg _)))
  obtain ⟨v,hv,hv'⟩ := segment_of_past hc
  refine ⟨v / exp (-log lam * n),?_,?_⟩
  · apply T.symm.injective.iterate n
    rw [inverse_E_iterate,div_mul_cancel₀ _ (exp_pos _).ne',hv]
  · rw [abs_div,abs_of_pos (exp_pos _),hv']
    exact div_le_div_of_nonneg_right (by linarith [hy n]) (exp_pos _).le

theorem tube_fast (ht : 0 < t) (hl : t < log lam) (x : X) (R : ℝ) :
    Tube T t R x ⊆ FastLeaf T t x := by
  intro y hy
  obtain ⟨_,hB⟩ := tube_parameters ht R
  obtain ⟨u,rfl,_⟩ := hB x y hy
  exact line_fast hl x u

end
end InvariantGraphs.ExampleCat
