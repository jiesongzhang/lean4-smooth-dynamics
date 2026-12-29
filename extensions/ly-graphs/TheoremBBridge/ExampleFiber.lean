import TheoremBBridge.ExampleChartTail

/-!
# Fiber uniqueness for the projective skew product

The affine dynamics has Lipschitz constant b on each fiber. Iterating
forward from the common compact chart gives uniqueness even at log b,
because the defining decay rate of a fast leaf is strictly larger.
-/

open Set Filter Topology Real
open InvariantGraphs InvariantGraphs.ExampleCat InvariantGraphs.ExampleProjective
open InvariantGraphs.ExampleVertical

namespace LedrappierYoung.CatModel
noncomputable section

variable {a b τ : ℝ}

private theorem step_bound (ha : 1 < a) (hab : a < b) (p v w : V) :
    dist (step a b p v) (step a b p w) ≤ b * dist v w := by
  have hp := (zero_lt_one.trans ha).le
  have hq := hp.trans hab.le
  simp only [Prod.dist_eq,step,Real.dist_eq,add_sub_add_right_eq_sub,← mul_sub,
    abs_mul,abs_of_nonneg hp,abs_of_nonneg hq]
  exact max_le (mul_le_mul hab.le (le_max_left _ _) (abs_nonneg _) hq)
    (mul_le_mul_of_nonneg_left (le_max_right _ _) hq)

private theorem iter_bound (ha : 1 < a) (hab : a < b) (p : ℕ → V) (v w : V) (n : ℕ) :
    dist (iterate a b p n v) (iterate a b p n w) ≤ b^n * dist v w := by
  induction n with
  | zero => simp [iterate]
  | succ n ih =>
    simp only [iterate, Function.comp_apply, pow_succ', mul_assoc]
    exact (step_bound ha hab _ _ _).trans
      (mul_le_mul_of_nonneg_left ih (zero_lt_one.trans (ha.trans hab)).le)

theorem scale_fast {Z : Type} [MetricSpace Z] {f : Z ≃ Z} {x y : Z} (hb : 0 < b)
    (hτ : log b ≤ τ) (hy : y ∈ FastLeaf f τ x) :
    Tendsto (fun n : ℕ => b^n * dist (f.symm^[n] x) (f.symm^[n] y)) atTop (𝓝 0) := by
  obtain ⟨s,hs,C,_,he⟩ := hy
  have hp := sub_pos.mpr (hτ.trans_lt hs)
  have ht : Tendsto (fun n : ℕ => C * exp (-(s - log b) * n)) atTop (𝓝 0) := by
    have hm := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hp
    simpa only [neg_mul,Function.comp_def,mul_zero] using (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hm)).const_mul C
  refine squeeze_zero' (.of_forall fun _ => by positivity) ?_ ht
  filter_upwards [he] with n hn
  refine (mul_le_mul_of_nonneg_left hn (pow_pos hb n).le).trans_eq ?_
  rw [show -(s - log b) * n = n * log b + -s * n by ring, exp_add, exp_nat_mul, exp_log hb]
  ring

variable {i : Bool} {z w : X × Plane} {K : Set V}

private theorem affine_bound (ha : 1 < a) (hab : a < b) (i : Bool)
    (hzw : z.1 = w.1) (hz : z.2 ∈ embed '' K) (hw : w.2 ∈ embed '' K) (n : ℕ) :
    let G := (system ha (ha.trans hab) i)^[n]
    (G z).2 ∈ range embed ∧ (G w).2 ∈ range embed ∧
    dist (coords (G z).2) (coords (G w).2) ≤ b^n * dist (coords z.2) (coords w.2) := by
  obtain ⟨x,v⟩ := z
  obtain ⟨y,u⟩ := w
  change x = y at hzw
  subst y
  obtain ⟨s,_,hs⟩ := hz
  obtain ⟨t,_,ht⟩ := hw
  change embed s = v at hs
  change embed t = u at ht
  subst v u
  simp only [system,skew_iterate_embed,coords_embed]
  exact ⟨mem_range_self _,mem_range_self _,iter_bound ha hab _ _ _ _⟩

theorem unique_projection (ha : 1 < a) (hab : a < b) (hb : b < lam) (i : Bool)
    (hτ : log b ≤ τ) (x : X) :
    InjOn Prod.fst (FastLeaf (system ha (ha.trans hab) i).toEquiv τ
      (sectionMap i (if i then b else a) x)) := by
  let F := system ha (ha.trans hab) i
  let g := sectionMap i (if i then b else a)
  have hp := (zero_lt_one.trans (ha.trans hab))
  have h := graph_properties ha hab hb i
  obtain ⟨K,hK,hg⟩ := chart_tail h ((log_pos (ha.trans hab)).le.trans hτ)
  obtain ⟨B,hB,hp'⟩ := compact_patch hK
  have hB' := zero_le_one.trans hB
  intro z hz w hw hzw
  have ht := ((scale_fast hp hτ hz).add (scale_fast hp hτ hw)).const_mul B
  rw [add_zero,mul_zero] at ht
  have both := (hg x z hz).and (hg x w hw)
  have aux (n : ℕ) (hn : (F.symm^[n] z).2 ∈ embed '' K ∧ (F.symm^[n] w).2 ∈ embed '' K) :
      z.2 ∈ range embed ∧ w.2 ∈ range embed ∧
      dist (coords z.2) (coords w.2) ≤ b^n *
        dist (coords (F.symm^[n] z).2) (coords (F.symm^[n] w).2) := by
    have hn' (q : X × Plane) : F^[n] (F.symm^[n] q) = q :=
      (Function.LeftInverse.iterate F.apply_symm_apply n) q
    have hpast : (F.symm^[n] z).1 = (F.symm^[n] w).1 := by
      rw [backward_base h,backward_base h,hzw]
    have hu := affine_bound ha hab i hpast hn.1 hn.2 n
    change (F^[n] (F.symm^[n] z)).2 ∈ _ ∧ (F^[n] (F.symm^[n] w)).2 ∈ _ ∧
      dist (coords (F^[n] (F.symm^[n] z)).2) (coords (F^[n] (F.symm^[n] w)).2) ≤ _ at hu
    rwa [hn',hn'] at hu
  have hd : dist (coords z.2) (coords w.2) ≤ 0 := by
    apply ge_of_tendsto ht
    filter_upwards [both] with n hn
    refine (aux n hn).2.2.trans ((mul_le_mul_of_nonneg_left
      (hp' _ hn.1 _ hn.2).1 (pow_pos hp n).le).trans ?_)
    have hd := dist_triangle (F.symm^[n] z) (F.symm^[n] (g x)) (F.symm^[n] w)
    rw [dist_comm (F.symm^[n] z) (F.symm^[n] (g x))] at hd
    rw [Prod.dist_eq] at hd
    have hv := le_of_max_le_right hd
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv hB')
      (pow_pos hp n).le).trans_eq ?_
    rw [mul_left_comm (b^n) B, mul_add (b^n)]
    rfl
  obtain ⟨n,hn⟩ := both.exists
  obtain ⟨⟨v,hv⟩,⟨u,hu⟩,_⟩ := aux n hn
  apply Prod.ext hzw
  rw [← hv,← hu] at hd ⊢
  rw [coords_embed,coords_embed] at hd
  exact congrArg embed (dist_le_zero.mp hd)

end
end LedrappierYoung.CatModel
