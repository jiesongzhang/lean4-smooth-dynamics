import TheoremBBridge.CLCenter

/-!
# The center foliation on the covering space

The same graph characterizes every point whose relative orbit is
subordinate to the two weights. This gives the flow law and invariance,
including the exact parameter change under the dynamics.
-/

open Filter Set
open scoped NNReal Topology BoundedContinuousFunction

namespace LedrappierYoung.StrongArc.Cone.Center
noncomputable section

variable {r : Fin 3 → ℝ} {ρ δ K : ℝ} {F : Coeff ≃ₜ Coeff} {x y z : Coeff}

/-- Relative trajectories with a uniform bound after rescaling in both time directions. -/
def Tracks (F : Coeff ≃ₜ Coeff) (ρ : ℝ) (x y : Coeff) : Prop :=
  ∃ C : ℝ, ∀ n : ℤ, ρ^n.natAbs * ‖traj F y n - traj F x n‖ ≤ C

theorem Tracks.refl (F : Coeff ≃ₜ Coeff) (ρ : ℝ) (x : Coeff) : Tracks F ρ x x :=
  ⟨0,by simp⟩

theorem Tracks.symm (h : Tracks F ρ x y) : Tracks F ρ y x := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C,fun n => ?_⟩
  rw [norm_sub_rev]
  exact hC _

theorem Tracks.trans (h : Tracks F ρ x y) (h' : Tracks F ρ y z) (hp : 0 < ρ) :
    Tracks F ρ x z := by
  obtain ⟨C,hC⟩ := h
  obtain ⟨D,hD⟩ := h'
  refine ⟨D+C,fun n => ?_⟩
  refine (mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub _ (traj F y n) _)
    (pow_nonneg hp.le _)).trans ?_
  rw [mul_add]
  exact add_le_add (hD n) (hC n)

theorem tracks_of_both {C D : ℝ}
    (hf : ∀ n : ℕ, ρ^n * ‖F^[n] y - F^[n] x‖ ≤ C)
    (hb : ∀ n : ℕ, ρ^n * ‖F.symm^[n] y - F.symm^[n] x‖ ≤ D) :
    Tracks F ρ x y := by
  refine ⟨max C D,fun n => ?_⟩
  rcases le_or_gt 0 n with hn | hn
  · lift n to ℕ using hn
    rw [traj_forward,traj_forward,Int.natAbs_natCast]
    exact le_max_of_le_left (hf n)
  obtain ⟨m,rfl⟩ : ∃ m : ℕ, n = -(m:ℤ) := ⟨n.natAbs,by omega⟩
  rw [traj_back,traj_back,Int.natAbs_neg,Int.natAbs_natCast]
  exact le_max_of_le_right (hb m)

theorem Tracks.future (h : Tracks F ρ x y) :
    ∃ C : ℝ, ∀ n : ℕ, ρ^n * ‖F^[n] y - F^[n] x‖ ≤ C := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C,fun n => ?_⟩
  simpa only [traj_forward,Int.natAbs_natCast] using hC n

theorem Tracks.past (h : Tracks F ρ x y) :
    ∃ C : ℝ, ∀ n : ℕ, ρ^n * ‖F.symm^[n] y - F.symm^[n] x‖ ≤ C := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C,fun n => ?_⟩
  simpa only [traj_back,Int.natAbs_neg,Int.natAbs_natCast] using hC (-n)

theorem Tracks.reverse (h : Tracks F ρ x y) : Tracks F.symm ρ x y := by
  obtain ⟨_,hf⟩ := h.future
  obtain ⟨_,hb⟩ := h.past
  exact tracks_of_both hb hf

theorem Tracks.map (h : Tracks F ρ x y) (hp : 0 < ρ) : Tracks F ρ (F x) (F y) := by
  obtain ⟨C,hC⟩ := h.future
  obtain ⟨D,hD⟩ := h.past
  refine tracks_of_both (C := C / ρ) (D := max ‖F y - F x‖ (ρ*D)) ?_ ?_
  · intro n
    rw [le_div_iff₀ hp,mul_right_comm,← pow_succ]
    exact hC (n+1)
  intro n
  cases n with
  | zero => simp
  | succ n =>
    apply le_max_of_le_right
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,
      F.symm_apply_apply,F.symm_apply_apply,pow_succ',mul_assoc]
    exact mul_le_mul_of_nonneg_left (hD _) hp.le

theorem Tracks.inverse (h : Tracks F ρ x y) (hp : 0 < ρ) : Tracks F ρ (F.symm x) (F.symm y) :=
  (h.reverse.map hp).reverse

variable (G : Gap r ρ δ K) (H : Chords F r δ)
include G H

theorem graph_tracks (x : Coeff) (s : ℝ) : Tracks F ρ x (graph G H x s) :=
  ⟨|s|,graph_bound G H x s⟩

theorem graph_unique (h : Tracks F ρ x y) : graph G H x (y 1 - x 1) = y := by
  obtain ⟨C,hC⟩ := h
  let v := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun n : ℤ => (scale ρ n)⁻¹ • (traj F y n - traj F x n)) C (fun n => by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (scale_pos G.rate _)),scale,inv_inv]
      exact hC n)
  have hv (n : ℤ) : v n = (scale ρ n)⁻¹ • (traj F y n - traj F x n) := rfl
  have he : v = orbit G (expansion_bounds G H x) (y 1 - x 1) := by
    refine orbit_unique G _ ?_ ?_
    · simp [hv,scale,traj_zero]
    intro n
    rw [expansion,hv,hv,smul_inv_smul₀ (scale_pos G.rate n).ne',
      add_sub_cancel,traj_next,traj_next,← scale_next G.rate,smul_smul,mul_inv,
      mul_left_comm,mul_inv_cancel₀ (ratio_pos G.rate _).ne',mul_one]
  rw [graph,← he,hv,traj_zero,traj_zero,scale,Int.natAbs_zero,pow_zero,inv_one,inv_one,
    one_smul,add_sub_cancel]

theorem graph_iff (x y : Coeff) (s : ℝ) :
    graph G H x s = y ↔ Tracks F ρ x y ∧ y 1 - x 1 = s := by
  constructor
  · rintro rfl
    exact ⟨graph_tracks G H _ _,by rw [graph_height,add_sub_cancel_left]⟩
  rintro ⟨h,rfl⟩
  exact graph_unique G H h

theorem graph_add (x : Coeff) (s t : ℝ) :
    graph G H (graph G H x s) t = graph G H x (s+t) := by
  refine (graph_iff G H _ _ _).mpr ⟨(graph_tracks G H x s).symm.trans
    (graph_tracks G H _ _) G.rate,?_⟩
  rw [graph_height,graph_height,← add_assoc,add_sub_cancel_left]

theorem graph_map (x : Coeff) (s : ℝ) :
    graph G H (F x) (F (graph G H x s) 1 - F x 1) = F (graph G H x s) :=
  graph_unique G H ((graph_tracks G H _ _).map G.rate)

theorem graph_inverse (x : Coeff) (s : ℝ) :
    graph G H (F.symm x) (F.symm (graph G H x s) 1 - F.symm x 1) = F.symm (graph G H x s) :=
  graph_unique G H ((graph_tracks G H _ _).inverse G.rate)

theorem graph_isometry (x : Coeff) : Isometry (graph G H x) := by
  refine Isometry.of_dist_eq fun s t => ?_
  rw [dist_eq_norm,Real.dist_eq,graph,graph,add_sub_add_left_eq_sub]
  refine le_antisymm (((orbit G (expansion_bounds G H x) s -
    orbit G (expansion_bounds G H x) t).norm_coe_le_norm 0).trans (orbit_lip _ _ s t)) ?_
  simpa only [Pi.sub_apply,orbit_height] using
    coeff_le (orbit G (expansion_bounds G H x) s 0 - orbit G (expansion_bounds G H x) t 0) 1

end
end LedrappierYoung.StrongArc.Cone.Center
