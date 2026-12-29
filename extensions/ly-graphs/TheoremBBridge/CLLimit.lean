import TheoremBBridge.CLOrbit

/-! At each fixed time the solution varies continuously for pointwise
convergence of the row maps. Uniform contraction controls the tail
of the fixed-point iteration independently of the time index. -/

open Filter Set
open scoped NNReal Topology BoundedContinuousFunction

namespace LedrappierYoung.StrongArc.Cone.Center
noncomputable section

variable {r : Fin 3 → ℝ} {ρ δ K s : ℝ} {B : ℤ → Coeff → Coeff}
variable {ι : Type} {l : Filter ι} {D : ι → ℤ → Coeff → Coeff}

theorem row_tendsto (H : ∀ i, Rows (D i) r δ)
    (h : ∀ n v, Tendsto (fun i => D i n v) l (𝓝 (B n v))) (n : ℤ)
    {v : ι → Coeff} {w : Coeff} (hv : Tendsto v l (𝓝 w)) (j : Fin 3) :
    Tendsto (fun i => D i n (v i) j) l (𝓝 (B n w j)) := by
  apply (tendsto_pi_nhds.mp (h n w) j).congr_dist
  have hd : Tendsto (fun i => (|r j|+δ) * ‖w-v i‖) l (𝓝 0) := by
    simpa using (tendsto_const_nhds.sub hv :
      Tendsto (fun i => w - v i) l (𝓝 (w-w))).norm.const_mul (|r j|+δ)
  exact squeeze_zero (fun _ => dist_nonneg) (fun i => by
    rw [Real.dist_eq]
    exact (H i).lip n w (v i) j) hd

theorem orbit_tendsto (G : Gap r ρ δ K) (H : ∀ i, Rows (D i) r δ) (P : Rows B r δ)
    (h : ∀ n v, Tendsto (fun i => D i n v) l (𝓝 (B n v)))
    {u : ι → ℝ} (hu : Tendsto u l (𝓝 s)) (n : ℤ) :
    Tendsto (fun i => orbit G (H i) (u i) n) l (𝓝 (orbit G P s n)) := by
  let v (m : ℕ) (i : ι) := (update G (H i) (u i))^[m] 0
  let w (m : ℕ) := (update G P s)^[m] 0
  have hv (m : ℕ) (k : ℤ) : Tendsto (fun i => v m i k) l (𝓝 (w m k)) := by
    induction m generalizing k with
    | zero => exact tendsto_const_nhds
    | succ m ih =>
      refine tendsto_pi_nhds.mpr fun j => ?_
      simp only [v,w,Function.iterate_succ_apply']
      change Tendsto (fun i => step (D i) r ρ (u i) (v m i) k j) l
        (𝓝 (step B r ρ s (w m) k j))
      by_cases hj : j = 1 ∧ k = 0
      · simp only [step,ite_eq_left hj]
        exact hu
      by_cases h' : j = 0 ∨ j = 1 ∧ 0 < k
      · simp only [step,ite_eq_right hj,ite_eq_left h']
        exact (row_tendsto H h _ (ih (k-1)) j).div_const _
      simp only [step,ite_eq_right hj,ite_eq_right h']
      exact ((tendsto_const_nhds.mul (tendsto_pi_nhds.mp (ih (k+1)) j)).sub
        ((row_tendsto H h k (ih k) j).sub
          (tendsto_const_nhds.mul (tendsto_pi_nhds.mp (ih k) j)))).div_const _
  have hdist {T : ℤ → Coeff → Coeff} (J : Rows T r δ) (s : ℝ) (m : ℕ) :
      dist ((update G J s)^[m] 0 n) (orbit G J s n) ≤ K^m * |s| := by
    rw [dist_eq_norm]
    refine (( ((update G J s)^[m] 0) - orbit G J s).norm_coe_le_norm n).trans ?_
    rw [← dist_eq_norm]
    have hi := (contracting G J s).2.iterate m
    have he : (update G J s)^[m] (orbit G J s) = orbit G J s :=
      ((contracting G J s).fixedPoint_isFixedPt.iterate m).eq
    have hd := hi.dist_le_mul 0 (orbit G J s)
    rw [he,dist_zero_left] at hd
    change _ ≤ ((⟨K,G.pos⟩ : ℝ≥0)^m : ℝ≥0) * ‖orbit G J s‖ at hd
    have hp : (((⟨K,G.pos⟩ : ℝ≥0)^m : ℝ≥0) : ℝ) = K^m := NNReal.coe_pow _ _
    have hd := hd.trans_eq (congrArg (fun z : ℝ => z * ‖orbit G J s‖) hp)
    refine hd.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg G.pos _))
    exact (BoundedContinuousFunction.norm_le (abs_nonneg _)).mpr (orbit_norm G J s)
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one G.pos G.small).mul_const (|s|+1)
  rw [zero_mul] at ht
  obtain ⟨m,hm⟩ := (ht.eventually (gt_mem_nhds (show 0 < ε/3 by positivity))).exists
  filter_upwards [(Metric.tendsto_nhds.mp (hv m n)) (ε/3) (by positivity),
    hu.abs.eventually (gt_mem_nhds (show |s| < |s|+1 by linarith))] with i hi hi'
  apply (dist_triangle4 _ (v m i n) (w m n) _).trans_lt
  have h1 : dist (orbit G (H i) (u i) n) (v m i n) < ε/3 := by
    rw [dist_comm]
    exact (hdist (H i) (u i) m).trans_lt ((mul_le_mul_of_nonneg_left hi'.le
      (pow_nonneg G.pos _)).trans_lt hm)
  have h2 : dist (w m n) (orbit G P s n) < ε/3 :=
    (hdist P s m).trans_lt ((mul_le_mul_of_nonneg_left (by linarith : |s| ≤ |s|+1)
      (pow_nonneg G.pos _)).trans_lt hm)
  linarith

end
end LedrappierYoung.StrongArc.Cone.Center
