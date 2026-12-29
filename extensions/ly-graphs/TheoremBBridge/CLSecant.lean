import TheoremBBridge.CLGraph

/-!
# Differentiating the center graph by secants

A rescaled chord of a solution is itself a bounded two-sided solution,
based along the first graph point. At each fixed time the rescaled maps
converge to the derivative along this new trajectory.
-/

open Filter Set
open scoped NNReal Topology BoundedContinuousFunction

namespace LedrappierYoung.StrongArc.Cone.Center
noncomputable section

variable {r : Fin 3 → ℝ} {ρ δ K : ℝ} {F : Coeff ≃ₜ Coeff}

def linear (F : Coeff ≃ₜ Coeff) (x : Coeff) (n : ℤ) (v : Coeff) :=
  fderiv ℝ F (traj F x n) v

def sec (F : Coeff ≃ₜ Coeff) (ρ : ℝ) (x : Coeff) (h : ℝ) :=
  expansion F x (fun n => scale ρ n * if h = 0 then 1 else h)

variable (G : Gap r ρ δ K) (H : Chords F r δ) (hF : ContDiff ℝ 1 F)

include G H in
theorem sec_rows (x : Coeff) (h : ℝ) : Rows (sec F ρ x h) r δ :=
  expansion_rows H x fun n => mul_ne_zero (scale_pos G.rate n).ne' (by split <;> simp_all)

include G H in
theorem orbit_slope (x : Coeff) (s : ℝ) {h : ℝ} (hh : h ≠ 0) :
    h⁻¹ • (orbit G (expansion_bounds G H x) (s+h) - orbit G (expansion_bounds G H x) s) =
      orbit G (sec_rows G H (graph G H x s) h) 1 := by
  let u := orbit G (expansion_bounds G H x)
  refine orbit_unique G _ ?_ ?_
  · change h⁻¹ * (orbit G _ (s+h) 0 1 - orbit G _ s 0 1) = 1
    rw [orbit_height,orbit_height,add_sub_cancel_left,inv_mul_cancel₀ hh]
  intro n
  change sec F ρ (graph G H x s) h n (h⁻¹ • (u (s+h) n - u s n)) =
    ratio ρ n • (h⁻¹ • (u (s+h) (n+1) - u s (n+1)))
  have h₁ : traj F (graph G H x s) n + (scale ρ n * h) •
      (h⁻¹ • (u (s+h) n - u s n)) = traj F (graph G H x (s+h)) n := by
    rw [← trajectory G H,← trajectory G H,← smul_smul,smul_inv_smul₀ hh,add_assoc,
      ← smul_add,add_sub_cancel]
  have h₂ : traj F (graph G H x (s+h)) (n+1) - traj F (graph G H x s) (n+1) =
      scale ρ (n+1) • (u (s+h) (n+1) - u s (n+1)) := by
    rw [← trajectory G H,← trajectory G H,add_sub_add_left_eq_sub,smul_sub]
  rw [sec,expansion,ite_eq_right hh,h₁,traj_next,traj_next,h₂,← scale_next G.rate n,
    smul_smul,smul_smul,mul_inv,mul_mul_mul_comm,inv_mul_cancel₀ (scale_pos G.rate n).ne',
    one_mul,mul_comm]

include hF in
theorem sec_limit (hp : 0 < ρ) (x : Coeff) (n : ℤ) (v : Coeff) :
    Tendsto (fun h => sec F ρ x h n v) (𝓝[≠] 0) (𝓝 (linear F x n v)) := by
  let y := traj F x n
  let d := scale ρ n
  have hd : d ≠ 0 := (scale_pos hp n).ne'
  have hu : HasDerivAt (fun t : ℝ => y + t • (d • v)) (d • v) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (d • v)).const_add y
  have ht : HasFDerivAt F (fderiv ℝ F y) (y + (0:ℝ) • (d • v)) := by
    simpa using (hF.differentiable one_ne_zero y).hasFDerivAt
  have he : HasDerivAt (fun t : ℝ => F (y + t • (d • v))) (fderiv ℝ F y (d • v)) 0 :=
    ht.comp_hasDerivAt 0 hu
  have hh := he.const_smul d⁻¹
  rw [map_smul,inv_smul_smul₀ hd] at hh
  apply hh.tendsto_slope_zero.congr'
  filter_upwards [self_mem_nhdsWithin] with h hn
  simp only [sec,expansion,ite_eq_right (show h ≠ 0 from hn),Pi.smul_apply,zero_add,zero_mul,zero_smul,
    add_zero,← smul_sub,smul_smul,mul_inv]
  rw [mul_comm h d,mul_comm h⁻¹ d⁻¹]

include G H hF in
theorem graph_deriv (x : Coeff) (s : ℝ)
    (H' : Rows (linear F (graph G H x s)) r δ) :
    HasDerivAt (graph G H x) (orbit G H' 1 0) s := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  apply (orbit_tendsto G (sec_rows G H (graph G H x s)) H'
    (sec_limit hF G.rate _) tendsto_const_nhds 0).congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [← orbit_slope G H x s (show h ≠ 0 from hh)]
  simp only [graph,add_sub_add_left_eq_sub]
  rfl

end
end LedrappierYoung.StrongArc.Cone.Center
