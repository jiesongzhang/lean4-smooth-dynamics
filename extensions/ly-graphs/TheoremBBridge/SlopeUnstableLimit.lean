import TheoremBBridge.SlopeUnstableOrbit

/-! Dependence of individual levels only requires pointwise convergence
of the rescaled maps. The contraction is uniform in the level. -/

open MeasureTheory Filter Set
open scoped NNReal Topology BoundedContinuousFunction

namespace LedrappierYoung.StrongArc.Cone.Backward

noncomputable section

variable {B : ℕ → Coeff → Coeff} {ρ a K s t : ℝ}

variable {ι : Type} {l : Filter ι}
    {D : ι → ℕ → Coeff → Coeff}

theorem tower_lip (H : Bounds B ρ a K) (n : ℕ) (v w : Coeff) :
    ‖B n v - B n w‖ ≤ (2*|a|+ρ) * ‖v-w‖ := by
  have hρ := rho_pos H
  have ha := fast_pos H
  have hd := norm_nonneg (v-w)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_
  intro i
  rw [Real.norm_eq_abs,Pi.sub_apply]
  by_cases hi : i = 2
  · subst i
    have e := H.error n v w
    rw [sub_sub_sub_comm,← mul_sub] at e
    refine (abs_sub_le _ (a * (v 2-w 2) + B n w 2) _).trans ?_
    rw [← sub_sub,sub_right_comm, add_sub_cancel_right, abs_mul]
    have h : |v 2 - w 2| ≤ ‖v-w‖ := coeff_le (v-w) 2
    refine (add_le_add e (mul_le_mul_of_nonneg_left h ha.le)).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by nlinarith [H.small]) hd
  exact (H.slow _ _ _ _ hi).trans (mul_le_mul_of_nonneg_right (by nlinarith [H.small]) hd)

theorem tower_tendsto (H : ∀ i, Bounds (D i) ρ a K)
    (h : ∀ n v, Tendsto (fun i => D i n v) l (𝓝 (B n v)))
    (n : ℕ) {v : ι → Coeff} {w : Coeff} (hv : Tendsto v l (𝓝 w)) :
    Tendsto (fun i => D i n (v i)) l (𝓝 (B n w)) := by
  apply (h n w).congr_dist
  have hd : Tendsto (fun i => (2*|a|+ρ) * ‖w-v i‖) l (𝓝 0) := by
    simpa using (tendsto_const_nhds.sub hv : Tendsto (fun i => w - v i) l (𝓝 (w-w))).norm.const_mul (2*|a|+ρ)
  exact squeeze_zero (fun _ => dist_nonneg) (fun i => by
    rw [dist_eq_norm]
    exact tower_lip (H i) n w (v i)) hd

theorem orbit_tendsto (H : ∀ i, Bounds (D i) ρ a K) (P : Bounds B ρ a K)
    (h : ∀ n v, Tendsto (fun i => D i n v) l (𝓝 (B n v)))
    {u : ι → ℝ} (hu : Tendsto u l (𝓝 s)) (n : ℕ) :
    Tendsto (fun i => orbit (H i) (u i) n) l (𝓝 (orbit P s n)) := by
  let v (m : ℕ) (i : ι) := (update (H i) (u i))^[m] 0
  let w (m : ℕ) := (update P s)^[m] 0
  have hv (m k : ℕ) : Tendsto (fun i => v m i k) l (𝓝 (w m k)) := by
    induction m generalizing k with
    | zero => exact tendsto_const_nhds
    | succ m ih =>
      refine tendsto_pi_nhds.mpr fun j => ?_
      simp only [v,w,Function.iterate_succ_apply']
      change Tendsto (fun i => update (H i) (u i) (v m i) k j) l (𝓝 (update P s (w m) k j))
      change Tendsto (fun i => step (D i) ρ a (u i) (v m i) k j) l (𝓝 (step B ρ a s (w m) k j))
      have hh (n : ℕ) (i : Fin 3) := (tendsto_pi_nhds.mp (tower_tendsto H h n (ih (n+1)))) i
      by_cases hj : j = 2
      · subst j
        cases k with
        | zero => exact hu
        | succ k =>
          simp only [step,ite_true,fastStep]
          exact ((tendsto_const_nhds.mul (tendsto_pi_nhds.mp (ih k) 2)).sub
            ((hh k 2).sub (tendsto_const_nhds.mul (tendsto_pi_nhds.mp (ih (k+1)) 2)))).div_const _
      simp only [step,ite_eq_right hj]
      exact (hh k j).div_const _
  have hdist {T : ℕ → Coeff → Coeff} (J : Bounds T ρ a K) (s : ℝ) (m : ℕ) :
      dist ((update J s)^[m] 0 n) (orbit J s n) ≤ K^m * |s| := by
    rw [dist_eq_norm]
    refine (( ((update J s)^[m] 0) - orbit J s).norm_coe_le_norm n).trans ?_
    rw [← dist_eq_norm]
    have hi := (contracting J s).2.iterate m
    have he : (update J s)^[m] (orbit J s) = orbit J s :=
      ((contracting J s).fixedPoint_isFixedPt.iterate m).eq
    have hd := hi.dist_le_mul 0 (orbit J s)
    rw [he,dist_zero_left] at hd
    change _ ≤ ((⟨K,J.pos⟩ : ℝ≥0)^m : ℝ≥0) * ‖orbit J s‖ at hd
    have hp : (((⟨K,J.pos⟩ : ℝ≥0)^m : ℝ≥0) : ℝ) = K^m := NNReal.coe_pow _ _
    have hd := hd.trans_eq (congrArg (fun z : ℝ => z * ‖orbit J s‖) hp)
    refine hd.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg J.pos _))
    exact (BoundedContinuousFunction.norm_le (abs_nonneg _)).mpr (orbit_norm J s)
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one P.pos P.small).mul_const (|s|+1)
  rw [zero_mul] at ht
  obtain ⟨m,hm⟩ := (ht.eventually (gt_mem_nhds (show 0 < ε/3 by positivity))).exists
  filter_upwards [(Metric.tendsto_nhds.mp (hv m n)) (ε/3) (by positivity),
    hu.abs.eventually (gt_mem_nhds (show |s| < |s|+1 by linarith))] with i hi hi'
  apply (dist_triangle4 _ (v m i n) (w m n) _).trans_lt
  have h1 : dist (orbit (H i) (u i) n) (v m i n) < ε/3 := by
    rw [dist_comm]
    exact (hdist (H i) (u i) m).trans_lt ((mul_le_mul_of_nonneg_left hi'.le
      (pow_nonneg P.pos _)).trans_lt hm)
  have h2 : dist (w m n) (orbit P s n) < ε/3 :=
    (hdist P s m).trans_lt ((mul_le_mul_of_nonneg_left (by linarith : |s| ≤ |s|+1)
      (pow_nonneg P.pos _)).trans_lt hm)
  linarith

end
end LedrappierYoung.StrongArc.Cone.Backward
