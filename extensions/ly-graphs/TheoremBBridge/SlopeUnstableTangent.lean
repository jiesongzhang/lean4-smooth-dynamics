import TheoremBBridge.SlopeUnstableLimit

/-! Tangent rescaling preserves the gap, uniformly in the level.
Differentiation of the bounded trajectory uses no implicit function theorem
on a sequence space, only pointwise convergence of rescaled secants. -/

open MeasureTheory Filter Set
open scoped NNReal Topology BoundedContinuousFunction

namespace LedrappierYoung.StrongArc.Cone.Backward

noncomputable section

variable {B : ℕ → Coeff → Coeff} {ρ a K s t : ℝ}

def sec (B : ℕ → Coeff → Coeff) (u : ℕ → Coeff) (d : ℕ → ℝ) (n : ℕ) (v : Coeff) :=
  (d n)⁻¹ • (B n (u n + d n • v) - B n (u n))

theorem bounds_sec (H : Bounds B ρ a K) (u : ℕ → Coeff) {d : ℕ → ℝ}
    (hd : ∀ n, d n ≠ 0) : Bounds (sec B u d) ρ a K := by
  refine ⟨H.rate,H.fast,H.margin,H.pos,H.small,by simp [sec],?_,?_⟩
  · intro n v w i hi
    have h := H.slow n (u n + d n • v) (u n + d n • w) i hi
    rw [add_sub_add_left_eq_sub,← smul_sub,norm_smul,Real.norm_eq_abs] at h
    simp only [sec,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,← mul_sub,sub_sub_sub_cancel_right,
      abs_mul,abs_inv]
    exact (inv_mul_le_iff₀ (abs_pos.mpr (hd n))).mpr (h.trans_eq (by ring))
  intro n v w
  have h := H.error n (u n + d n • v) (u n + d n • w)
  rw [add_sub_add_left_eq_sub,← smul_sub,norm_smul,Real.norm_eq_abs] at h
  let J (p : Coeff) := B n (u n + d n • p) 2 - a * (u n + d n • p) 2
  have e (p : Coeff) : sec B u d n p 2 - a * p 2 =
      (d n)⁻¹ * (J p - (B n (u n) 2 - a * u n 2)) := by
    simp only [sec,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul,J]
    field_simp [hd n]
    ring
  rw [e,e,← mul_sub,sub_sub_sub_cancel_right,abs_mul,abs_inv]
  exact (inv_mul_le_iff₀ (abs_pos.mpr (hd n))).mpr (h.trans_eq (by ring))

theorem bounds_limit {ι : Type} {l : Filter ι} [NeBot l] {D : ι → ℕ → Coeff → Coeff}
    (H : ∀ i, Bounds (D i) ρ a K)
    (h : ∀ n v, Tendsto (fun i => D i n v) l (𝓝 (B n v))) : Bounds B ρ a K := by
  obtain ⟨j,_⟩ := (show ∀ᶠ _i in l, True from .of_forall fun _ => trivial).exists
  refine ⟨(H j).rate,(H j).fast,(H j).margin,(H j).pos,(H j).small,?_,?_,?_⟩
  · intro n
    exact tendsto_nhds_unique (h n 0) (tendsto_const_nhds.congr'
      (.of_forall fun i => ((H i).zero n).symm))
  · intro n v w k hk
    exact le_of_tendsto ((tendsto_pi_nhds.mp (h n v) k).sub
      (tendsto_pi_nhds.mp (h n w) k)).abs (.of_forall fun i => (H i).slow n v w k hk)
  intro n v w
  exact le_of_tendsto (((tendsto_pi_nhds.mp (h n v) 2).sub_const _).sub
    ((tendsto_pi_nhds.mp (h n w) 2).sub_const _)).abs (.of_forall fun i => (H i).error n v w)

def tangent (B : ℕ → Coeff → Coeff) (u : ℕ → Coeff) (n : ℕ) (v : Coeff) :=
  fderiv ℝ (B n) (u n) v

def chooseSec (B : ℕ → Coeff → Coeff) (u : ℕ → Coeff) (h : ℝ) :=
  sec B u (fun _ => if h = 0 then 1 else h)

theorem choose_bound (H : Bounds B ρ a K) (u : ℕ → Coeff) (h : ℝ) :
    Bounds (chooseSec B u h) ρ a K :=
  bounds_sec H u fun _ => by split <;> simp_all

theorem sec_limit (u : ℕ → Coeff) (hB : ∀ n, DifferentiableAt ℝ (B n) (u n))
    (n : ℕ) (v : Coeff) :
    Tendsto (fun h => chooseSec B u h n v) (𝓝[≠] 0) (𝓝 (tangent B u n v)) := by
  have hd : HasDerivAt (fun t : ℝ => u n + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add (u n)
  have he : HasDerivAt (fun t : ℝ => B n (u n + t • v)) (tangent B u n v) 0 := by
    have ht : HasFDerivAt (B n) (fderiv ℝ (B n) (u n)) (u n + (0:ℝ) • v) := by
      simpa using (hB n).hasFDerivAt
    exact ht.comp_hasDerivAt 0 hd
  apply he.tendsto_slope_zero.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  simp [chooseSec,sec,show h ≠ 0 from hh]

theorem tangent_bounds (H : Bounds B ρ a K) (u : ℕ → Coeff)
    (hB : ∀ n, DifferentiableAt ℝ (B n) (u n)) : Bounds (tangent B u) ρ a K :=
  bounds_limit (choose_bound H u) (sec_limit u hB)

def base (H : Bounds B ρ a K) (s : ℝ) (n : ℕ) := orbit H s (n+1)

theorem orbit_slope (H : Bounds B ρ a K) (s : ℝ) {h : ℝ} (hh : h ≠ 0) :
    h⁻¹ • (orbit H (s+h) - orbit H s) = orbit (choose_bound H (base H s) h) 1 := by
  refine orbit_unique _ ?_ ?_
  · change h⁻¹ * (orbit H (s+h) 0 2 - orbit H s 0 2) = 1
    rw [orbit_height,orbit_height,add_sub_cancel_left,inv_mul_cancel₀ hh]
  intro n
  change chooseSec B (base H s) h n (h⁻¹ • (orbit H (s+h) (n+1) - orbit H s (n+1))) =
    ρ • (h⁻¹ • (orbit H (s+h) n - orbit H s n))
  simp only [chooseSec,sec,base,ite_eq_right hh,smul_inv_smul₀ hh,
    add_sub_cancel,orbit_rec,← smul_sub]
  exact smul_comm _ _ _

theorem orbit_deriv (H : Bounds B ρ a K) (s : ℝ)
    (hB : ∀ n, DifferentiableAt ℝ (B n) (base H s n)) (n : ℕ) :
    HasDerivAt (fun t => orbit H t n) (orbit (tangent_bounds H (base H s) hB) 1 n) s := by
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  apply (orbit_tendsto (choose_bound H (base H s)) (tangent_bounds H (base H s) hB)
    (sec_limit _ hB) tendsto_const_nhds n).congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact (congrArg (fun v : Seq => v n) (orbit_slope H s (show h ≠ 0 from hh))).symm

end
end LedrappierYoung.StrongArc.Cone.Backward
