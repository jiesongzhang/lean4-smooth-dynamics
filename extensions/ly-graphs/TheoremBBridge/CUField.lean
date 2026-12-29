import TheoremBBridge.CUGraph
import TheoremBBridge.SlopeUnstableSmooth

/-! # Linearized orbits

The family of weighted derivative recurrences has the same contraction
bounds as the secants. At each level the solution is linear in the
prescribed coordinates and depends continuously on the base point.
-/

open Filter Set
open scoped NNReal Topology BoundedContinuousFunction

namespace LedrappierYoung.StrongArc.Cone.CU

noncomputable section

open Backward (Seq diff sec expansion chooseSec sec_limit tangent linear)

variable {B : ℕ → Coeff → Coeff} {r : Fin 3 → ℝ} {ρ K : ℝ}

theorem bounds_limit {ι : Type} {l : Filter ι} [NeBot l] {D : ι → ℕ → Coeff → Coeff}
    (H : ∀ i, Bounds (D i) ρ r K)
    (h : ∀ n v, Tendsto (fun i => D i n v) l (𝓝 (B n v))) : Bounds B ρ r K := by
  obtain ⟨j,_⟩ := (show ∀ᶠ _i in l, True from .of_forall fun _ => trivial).exists
  refine ⟨(H j).rate,(H j).margin,(H j).pos,(H j).small,?_,?_,?_⟩
  · intro n
    exact tendsto_nhds_unique (h n 0) (tendsto_const_nhds.congr'
      (.of_forall fun i => ((H i).zero n).symm))
  · intro n v w
    exact le_of_tendsto ((tendsto_pi_nhds.mp (h n v) 0).sub
      (tendsto_pi_nhds.mp (h n w) 0)).abs (.of_forall fun i => (H i).slow n v w)
  intro n v w k hk
  exact le_of_tendsto (((tendsto_pi_nhds.mp (h n v) k).sub_const _).sub
    ((tendsto_pi_nhds.mp (h n w) k).sub_const _)).abs (.of_forall fun i => (H i).error n v w k hk)

theorem choose_bound (H : Bounds B ρ r K) (h : ℝ) :
    Bounds (chooseSec B 0 h) ρ r K :=
  bounds_sec H _ fun _ => by split <;> simp_all

theorem orbit_slope (H : Bounds B ρ r K) (v : ℝ × ℝ) {h : ℝ} (hh : h ≠ 0) :
    h⁻¹ • orbit H (h • v) = orbit (choose_bound H h) v := by
  refine orbit_unique _ ?_ ?_
  · change axes (h⁻¹ • orbit H (h • v) 0) = v
    rw [map_smul,orbit_axes,inv_smul_smul₀ hh]
  intro n
  change chooseSec B 0 h n (h⁻¹ • orbit H (h • v) (n+1)) =
    ρ • (h⁻¹ • orbit H (h • v) n)
  simp only [chooseSec,sec,Pi.zero_apply,ite_eq_right hh,smul_inv_smul₀ hh,
    zero_add,H.zero,sub_zero,orbit_rec]
  exact smul_comm _ _ _

variable {F : Coeff ≃ₜ Coeff} (H : Bounds (diff F) ρ r K) (hF : ContDiff ℝ 1 F)

set_option maxHeartbeats 600000
include H hF

theorem expansion_zero (x : Coeff) (n : ℕ) :
    HasFDerivAt (expansion F ρ x n) (fderiv ℝ F (F.symm^[n+1] x)) 0 := by
  let p := F.symm^[n+1] x
  let d := ρ^(n+1)
  have hd : d ≠ 0 := (pow_pos H.rate _).ne'
  have hg : HasFDerivAt (fun v : Coeff => p + d⁻¹ • v)
      (d⁻¹ • ContinuousLinearMap.id ℝ Coeff) 0 :=
    ((hasFDerivAt_id (𝕜 := ℝ) (0 : Coeff)).const_smul d⁻¹).const_add p
  have hh : HasFDerivAt F (fderiv ℝ F p) (p + d⁻¹ • (0 : Coeff)) := by
    simpa using (hF.differentiable one_ne_zero p).hasFDerivAt
  have he := (((hh.comp (0 : Coeff) (f := fun v : Coeff => p + d⁻¹ • v) hg).sub_const (F p)).const_smul d)
  have hEq : d • (fderiv ℝ F p).comp (d⁻¹ • ContinuousLinearMap.id ℝ Coeff) = fderiv ℝ F p := by
    ext v
    simp [smul_inv_smul₀ hd]
  rw [hEq] at he
  have hh' : expansion F ρ x n = fun v => d • (F (p + d⁻¹ • v) - F p) := by
    funext v
    simp only [expansion,sec,diff,inv_inv,sub_sub_sub_cancel_right]
    rfl
  rw [hh']
  exact he

theorem secants_linear (x : Coeff) (n : ℕ) (v : Coeff) :
    Tendsto (fun h => chooseSec (expansion F ρ x) 0 h n v) (𝓝[≠] 0)
      (𝓝 (linear F x n v)) := by
  have he := sec_limit (B := expansion F ρ x) 0
    (fun k => (expansion_zero H hF x k).differentiableAt) n v
  rw [tangent,Pi.zero_apply,(expansion_zero H hF x n).fderiv] at he
  exact he

theorem linear_bounds (x : Coeff) : Bounds (linear F x) ρ r K :=
  bounds_limit (choose_bound (expansion_bounds H x)) (secants_linear H hF x)

theorem linear_add (x : Coeff) (v w : ℝ × ℝ) :
    orbit (linear_bounds H hF x) (v + w) =
      orbit (linear_bounds H hF x) v + orbit (linear_bounds H hF x) w := by
  symm
  let T := linear_bounds H hF x
  apply orbit_unique
  · change axes (orbit T v 0 + orbit T w 0) = _
    rw [map_add,orbit_axes,orbit_axes]
  intro n
  change linear F x n (orbit T v (n+1) + orbit T w (n+1)) =
    ρ • (orbit T v n + orbit T w n)
  have h (a b : Coeff) : linear F x n (a+b) = linear F x n a + linear F x n b :=
    map_add _ _ _
  rw [h,orbit_rec T,orbit_rec T,smul_add]

theorem linear_smul (x : Coeff) (t : ℝ) (v : ℝ × ℝ) :
    orbit (linear_bounds H hF x) (t • v) = t • orbit (linear_bounds H hF x) v := by
  symm
  let T := linear_bounds H hF x
  apply orbit_unique
  · change axes (t • orbit T v 0) = _
    rw [map_smul,orbit_axes]
  intro n
  change linear F x n (t • orbit T v (n+1)) = ρ • (t • orbit T v n)
  have h (a : Coeff) : linear F x n (t • a) = t • linear F x n a :=
    map_smul _ _ _
  rw [h,orbit_rec T,smul_comm]

/-- Derivative of the parametrization in displacement coordinates. -/
def field (H : Bounds (diff F) ρ r K) (hF : ContDiff ℝ 1 F) (x : Coeff) : ℝ × ℝ →L[ℝ] Coeff :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => orbit (linear_bounds H hF x) v 0
      map_add' := fun v w => congrArg (fun p : Seq => p 0) (linear_add H hF x v w)
      map_smul' := fun t v => congrArg (fun p : Seq => p 0) (linear_smul H hF x t v) }

theorem field_apply (x : Coeff) (v : ℝ × ℝ) :
    field H hF x v = orbit (linear_bounds H hF x) v 0 := rfl

theorem field_axes (x : Coeff) (v : ℝ × ℝ) : axes (field H hF x v) = v :=
  orbit_axes _ v

theorem field_continuous : Continuous (field H hF) := by
  rw [continuous_clm_apply]
  intro u
  rw [continuous_iff_continuousAt]
  intro x
  simp only [field_apply]
  apply orbit_tendsto (linear_bounds H hF) _ _ tendsto_const_nhds
  intro n v
  have hc := hF.continuous_fderiv one_ne_zero
  have hc' : Continuous (fun y => linear F y n v) :=
    (hc.comp (F.symm.continuous.iterate (n+1))).clm_apply (continuous_const (y := v))
  exact hc'.continuousAt

end
end LedrappierYoung.StrongArc.Cone.CU
