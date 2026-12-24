import PesinBridge.Leaves

/-!
# Lifting a Lipschitz factor to local fast leaves

The exponential estimates are uniform for all backward times, including
time zero. This forces the projected points of a small disc to lie on a
single local branch of the immersed leaf, even when other branches return
arbitrarily close to its centre.
-/

open Filter Metric Set Topology
open scoped NNReal
open RenormalisationCLT.PesinCore RenormalisationCLT.PesinCore.DominatedSystem
open RenormalisationCLT.PesinUnstable

namespace SmoothDynamics.Pesin

variable {U S : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [CompleteSpace U] [CompleteSpace S]
  {sys : DominatedSystem U S} {r₀ r : sys.Rate}
  {X : Type*} [PseudoMetricSpace X]
  {T : X ≃ X} {Φ : ℤ → U × S → X} {ρ : ℕ → ℝ} {τ : ℝ}

namespace FastCharts

variable (C : FastCharts r₀ r T Φ ρ τ)
include C

/-- An orbit staying in the prescribed tube already lies on the chart
graph at time zero. We retain the quantitative bound on its parameter. -/
theorem plaque_of_backward_estimate {y : X}
    (hy : ∀ i : ℕ, dist (T.symm^[i] (Φ 0 0)) (T.symm^[i] y) < C.D * Real.exp (-τ * i)) :
    ∃ u : U, ‖u‖ < ρ 0 ∧ ‖u‖ ≤ C.B * dist (Φ 0 0) y ∧
      Φ 0 (gpt r 0 u) = y ∧ leafParamOnRadii r T Φ ρ u = y := by
  choose z hz he hdist using fun i => C.inverse i (T.symm^[i] y) (hy i)
  have ho : sys.IsBackwardOrbit 0 z := by
    intro i
    rw [show (0 : ℤ) - (i : ℤ) - 1 = -((i : ℤ) + 1) by ring]
    apply C.overlap i _ _ (hz (i+1)) (hz i)
    have h := he (i+1)
    rw [Nat.cast_succ] at h
    rw [h, he i, Function.iterate_succ_apply', T.apply_symm_apply]
  have hg : GrowthBounded r₀.γ z := by
    refine ⟨C.B * C.D, fun i => ?_⟩
    calc
      ‖z i‖ ≤ C.B * Real.exp (C.ε * i) * (C.D * Real.exp (-τ * i)) :=
        (hdist i).trans (mul_le_mul_of_nonneg_left (hy i).le
          (mul_nonneg C.B_nonneg (Real.exp_pos _).le))
      _ = C.B * C.D * Real.exp (-((τ - C.ε) * i)) := by
        rw [show -((τ - C.ε) * (i : ℝ)) = C.ε * i + -τ * i by ring, Real.exp_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (neg_le_neg (mul_le_mul_of_nonneg_right C.lower (Nat.cast_nonneg _))))
        (mul_nonneg C.B_nonneg C.D_pos.le)
  have hγ : r₀.γ ≤ r.γ :=
    C.lower.trans ((sub_le_self _ C.eps_nonneg).trans
      (C.upper.le.trans (sub_le_self _ C.eps_nonneg)))
  have eq := (sys.mem_unstableSet_iff r₀ 0 (z 0)).mp ⟨z, rfl, ho, hg⟩
  rw [graphMap_eq_of_rate_le r₀ r hγ] at eq
  have hp : gpt r 0 (z 0).1 = z 0 := Prod.ext rfl eq.symm
  have hsmall := (norm_fst_le (z 0)).trans_lt (hz 0)
  have himg : Φ 0 (gpt r 0 (z 0).1) = y := by rw [hp]; simpa using he 0
  refine ⟨(z 0).1, hsmall, (norm_fst_le _).trans ?_, himg, ?_⟩
  · simpa using hdist 0
  · rw [leafParamOnRadii_eq_term C.slow C.realizes C.tempered.le (k := 0)
      (by simpa using hsmall)]
    simpa [term] using himg

/-- The factor on the right vanishes linearly with the leaf parameter. -/
theorem local_decay {u : U} (hu : ‖u‖ < ρ 0) (i : ℕ) :
    dist (T.symm^[i] (Φ 0 0)) (T.symm^[i] (leafParamOnRadii r T Φ ρ u))
      ≤ C.K * ‖u‖ * Real.exp (-τ * i) := by
  refine (dist_symm_iterate_leafParamOnRadii_le C.slow C.realizes C.tempered.le C.radius
    C.K_nonneg C.forward (u := u) (k := 0) (by simpa using hu) (Nat.zero_le i)).trans ?_
  rw [neg_mul]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right C.upper.le (Nat.cast_nonneg _))))
    (mul_nonneg C.K_nonneg (norm_nonneg _))

end FastCharts

/-- The two estimates needed for lifting a factor map in leaf coordinates.
The inverse estimate is only imposed on points whose entire backward
trajectory remains in an exponentially shrinking tube. -/
structure LeafControl (T : X ≃ X) (τ : ℝ) (P : U → X) (e : X → U) : Prop where
  decay : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ u in 𝓝 (0 : U), ∀ i : ℕ,
    dist (T.symm^[i] (P 0)) (T.symm^[i] (P u)) ≤ K * ‖u‖ * Real.exp (-τ * i)
  inverse : ∃ D B : ℝ, 0 < D ∧ 0 ≤ B ∧ ∀ y : X,
    (∀ i : ℕ, dist (T.symm^[i] (P 0)) (T.symm^[i] y) < D * Real.exp (-τ * i)) →
      P (e y) = y ∧ ‖e y‖ ≤ B * dist (P 0) y

/-- A horizontal chart coordinate recovers the small branch of the leaf. -/
theorem FastCharts.control (C : FastCharts r₀ r T Φ ρ τ)
    (e : X → U) (he : ∀ p : U × S, ‖p‖ < ρ 0 → e (Φ 0 p) = p.1) :
    LeafControl T τ (leafParamOnRadii r T Φ ρ) e := by
  constructor
  · refine ⟨C.K, C.K_nonneg, ?_⟩
    filter_upwards [ball_mem_nhds (0 : U) C.radius] with u hu
    rw [leafParamOnRadii_zero C.slow C.realizes C.tempered.le C.radius]
    exact C.local_decay (mem_ball_zero_iff.mp hu)
  · refine ⟨C.D, C.B, C.D_pos, C.B_nonneg, ?_⟩
    rw [leafParamOnRadii_zero C.slow C.realizes C.tempered.le C.radius]
    intro y hy
    obtain ⟨u, hu, hb, hφ, hP⟩ := C.plaque_of_backward_estimate hy
    have hu' : e y = u := by
      rw [← hφ, he _ (by rwa [norm_gpt])]
      rfl
    rw [hu']
    exact ⟨hP, hb⟩

namespace LeafControl

variable {V Y : Type*} [NormedAddCommGroup V] [PseudoMetricSpace Y]
    {T' : Y ≃ Y} {P : U → X} {P' : V → Y} {e : X → U} {e' : Y → V}
    {proj : X → Y} {L : ℝ≥0}

omit [NormedSpace ℝ U] [CompleteSpace U] in
/-- Uniform radial bound for the lift of a factor map. -/
theorem lift_bound (up : LeafControl T τ P e) (down : LeafControl T' τ P' e')
    (hproj : Function.Semiconj proj T T') (hL : LipschitzWith L proj)
    (hc : proj (P 0) = P' 0) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ u in 𝓝 (0 : U), P' (e' (proj (P u))) = proj (P u) ∧
      ‖e' (proj (P u))‖ ≤ H * ‖u‖ := by
  obtain ⟨K, hK, hd⟩ := up.decay
  obtain ⟨D, B, hD, hB, hi⟩ := down.inverse
  have hback : Function.Semiconj proj T.symm T'.symm := by
    intro x
    apply T'.injective
    rw [← hproj, T.apply_symm_apply, T'.apply_symm_apply]
  have hsmall : ∀ᶠ u in 𝓝 (0 : U), L.val * K * ‖u‖ < D :=
    (continuousAt_const.mul continuousAt_id.norm).eventually_lt_const (by simpa using hD)
  refine ⟨B * (L.val * K), mul_nonneg hB (mul_nonneg L.coe_nonneg hK), ?_⟩
  filter_upwards [hd, hsmall] with u hu hus
  have hdist (i : ℕ) :
      dist (T'.symm^[i] (P' 0)) (T'.symm^[i] (proj (P u))) ≤
        L.val * K * ‖u‖ * Real.exp (-τ * i) := by
    rw [← hc, ← hback.iterate_right i (P 0), ← hback.iterate_right i (P u),
      mul_assoc L.val K, mul_assoc L.val]
    exact hL.dist_le_mul_of_le (hu i)
  obtain ⟨heq, hb⟩ := hi _ (fun i =>
    (hdist i).trans_lt (mul_lt_mul_of_pos_right hus (Real.exp_pos _)))
  refine ⟨heq, ?_⟩
  rw [mul_assoc B]
  exact hb.trans (mul_le_mul_of_nonneg_left (by simpa using hdist 0) hB)

omit [NormedSpace ℝ U] [CompleteSpace U] in
/-- In a neighborhood of zero the projected leaf is contained in the
chosen local branch through the base point. The lift tends to zero in
the parameter space, hence also in the leaf topology. -/
theorem local_lift (up : LeafControl T τ P e) (down : LeafControl T' τ P' e')
    (hproj : Function.Semiconj proj T T') (hL : LipschitzWith L proj)
    (hc : proj (P 0) = P' 0) :
    let f := fun u => e' (proj (P u))
    f 0 = 0 ∧ Tendsto f (𝓝 0) (𝓝 0) ∧ ∀ᶠ u in 𝓝 (0 : U), P' (f u) = proj (P u) := by
  obtain ⟨H, _, hh⟩ := up.lift_bound down hproj hL hc
  refine ⟨norm_le_zero_iff.mp (by simpa using hh.self_of_nhds.2),
    squeeze_zero_norm' (hh.mono fun _ h => h.2) ?_, hh.mono fun _ h => h.1⟩
  have h : ContinuousAt (fun u : U => H * ‖u‖) 0 := continuousAt_const.mul continuousAt_id.norm
  simpa only [norm_zero, mul_zero] using h.tendsto

end LeafControl
end SmoothDynamics.Pesin
