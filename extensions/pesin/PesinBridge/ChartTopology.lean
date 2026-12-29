import PesinBridge.TubeTopology
import RenormalisationCLT.Pesin.Unstable.LeafPathLift

/-!
# Tube topology on an assembled unstable graph

At any parameter a fixed backward iterate reads the parameter from a
single local graph. A sufficiently small tube stays on that same graph.
In the opposite direction, the strict gap between the graph rate and
the tube rate controls the entire tail uniformly on a parameter neighborhood.
-/

open Set Filter Metric Topology InvariantGraphs
open RenormalisationCLT.PesinCore RenormalisationCLT.PesinCore.DominatedSystem
open RenormalisationCLT.PesinUnstable

namespace SmoothDynamics.Pesin.FastCharts

variable {U S : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [CompleteSpace S]
    {sys : DominatedSystem U S} {r₀ r : sys.Rate}
    {X : Type*} [MetricSpace X] {T : X ≃ X} {ρ : ℕ → ℝ} {τ : ℝ}
    {Φ : ℤ → U × S → X}

section General

variable (C : FastCharts r₀ r T Φ ρ τ)
include C

/-- The chart depth is fixed before the point is chosen. -/
theorem plaque_of_tail {y : X} (n : ℕ)
    (h : ∀ i ≥ n, dist (T.symm^[i] (Φ 0 0)) (T.symm^[i] y) <
      min C.D 1 * Real.exp (-τ * i)) :
    T.symm^[n] y ∈ Φ (-(n : ℤ)) '' {p | p ∈ sys.unstableSet r.γ (-(n : ℤ)) ∧ ‖p‖ < ρ n} := by
  have hr : r₀.γ ≤ r.γ :=
    C.lower.trans ((sub_le_self _ C.eps_nonneg).trans
      (C.upper.le.trans (sub_le_self _ C.eps_nonneg)))
  have htail (j : ℕ) :
      dist (T.symm^[n+j] (Φ 0 0)) (T.symm^[n+j] y) < C.D * Real.exp (-τ * (n+j : ℕ)) ∧
      dist (T.symm^[n+j] (Φ 0 0)) (T.symm^[n+j] y) < Real.exp (-τ * (n+j : ℕ)) := by
    have ht := h (n+j) (Nat.le_add_right n j)
    rwa [min_mul_of_nonneg _ _ (Real.exp_pos _).le, one_mul, lt_min_iff] at ht
  choose z hz he hdist using fun j =>
    C.inverse (n + j) (T.symm^[n + j] y) (htail j).1
  have horb : sys.IsBackwardOrbit (-(n : ℤ)) z := by
    intro j
    have hstep := C.overlap (n + j) (z (j + 1)) (z j)
      (by simpa only [Nat.add_assoc] using hz (j + 1)) (hz j)
    rw [show -(n : ℤ) - (j : ℤ) - 1 = -(((n + j : ℕ) : ℤ) + 1) by push_cast; ring]
    apply hstep
    have e := he (j + 1)
    rw [← Nat.add_assoc, Nat.cast_add (n + j) 1, Nat.cast_one] at e
    rw [e, he j, Function.iterate_succ_apply', Equiv.apply_symm_apply]
  have hg : GrowthBounded r₀.γ z := by
    refine ⟨C.B * Real.exp (-(r₀.γ * n)), fun j => ?_⟩
    calc
      ‖z j‖ ≤ C.B * Real.exp (C.ε * (n + j : ℕ)) * Real.exp (-τ * (n + j : ℕ)) :=
        (hdist j).trans (mul_le_mul_of_nonneg_left (htail j).2.le
          (mul_nonneg C.B_nonneg (Real.exp_pos _).le))
      _ = C.B * Real.exp (-((τ - C.ε) * (n + j : ℕ))) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ C.B * Real.exp (-(r₀.γ * (n + j : ℕ))) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (neg_le_neg (mul_le_mul_of_nonneg_right C.lower (Nat.cast_nonneg _)))) C.B_nonneg
      _ = _ := by rw [Nat.cast_add, mul_add, neg_add, Real.exp_add, mul_assoc]
  have hp : z 0 ∈ sys.unstableSet r₀.γ (-(n : ℤ)) := ⟨z, rfl, horb, hg⟩
  have hp' := (sys.mem_unstableSet_iff r₀ _ _).mp hp
  rw [graphMap_eq_of_rate_le r₀ r hr] at hp'
  exact ⟨z 0, ⟨(sys.mem_unstableSet_iff r _ _).mpr hp', hz 0⟩, he 0⟩

/-- A single depth and a positive radius work simultaneously on the full tube. -/
theorem exists_tube_in_plaque (u : U) :
    ∃ (k : ℕ) (R : ℝ), 0 < R ∧ ∀ y ∈ Tube T τ R (leafParamOnRadii r T Φ ρ u),
      T.symm^[k] y ∈ Φ (-(k : ℤ)) '' {p | p ∈ sys.unstableSet r.γ (-(k : ℤ)) ∧ ‖p‖ < ρ k} := by
  let R := min C.D 1 / 2
  have hr : 0 < R := half_pos (lt_min C.D_pos zero_lt_one)
  have hu : leafParamOnRadii r T Φ ρ u ∈ FastLeaves.leaf T τ (Φ 0 0) := by
    rw [← C.range_eq_leaf]
    exact mem_range_self _
  obtain ⟨k, hk⟩ := eventually_atTop.mp (FastLeaves.eventually_dist_lt hu hr
    (R := fun i => R * Real.exp (-τ * i)) (.of_forall fun _ => le_rfl))
  refine ⟨k, R, hr, fun y hy => C.plaque_of_tail k (fun i hi => ?_)⟩
  refine (dist_triangle _ _ _).trans_lt ((add_lt_add_of_lt_of_le (hk i hi) (hy i)).trans_eq ?_)
  dsimp [R]
  ring

/-- The stronger asymptotic rate makes a common parameter neighborhood
fit into the desired closed tube, including the finite initial segment. -/
theorem preimage_tube_mem (hi : Continuous T.symm) (hp : Continuous (leafParamOnRadii r T Φ ρ))
    (u : U) (R : ℝ) (hR : 0 < R) :
    (leafParamOnRadii r T Φ ρ) ⁻¹' Tube T τ R (leafParamOnRadii r T Φ ρ u) ∈ 𝓝 u := by
  let P := leafParamOnRadii r T Φ ρ
  obtain ⟨k, _, hk⟩ := exists_preIter_lt_radius_from C.slow C.tempered C.radius u 0
  have hlim : Tendsto (fun i : ℕ => Real.exp ((τ - (r.γ - C.ε)) * i)) atTop (𝓝 0) :=
    (Real.summable_exp_nat_mul_of_ge (sub_neg.mpr C.upper) (fun _ => le_rfl)).tendsto_atTop_zero
  have hsmall : ∀ᶠ i : ℕ in atTop, C.K * (‖u‖ + (‖u‖ + 1)) *
      Real.exp ((τ - (r.γ - C.ε)) * i) < R :=
    (hlim.const_mul _).eventually_lt_const (by simpa using hR)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hsmall
  have hhead : ∀ᶠ v in 𝓝 u, ∀ i ∈ Iio (max k N), dist (T.symm^[i] (P u)) (T.symm^[i] (P v)) <
      R * Real.exp (-τ * i) := by
    refine (eventually_all_finite (finite_Iio _)).mpr (fun i _ => ?_)
    have hcont : Continuous (fun v => dist (T.symm^[i] (P u)) (T.symm^[i] (P v))) :=
      continuous_const.dist ((hi.iterate i).comp hp)
    exact hcont.continuousAt.eventually_lt_const (by simpa using mul_pos hR (Real.exp_pos (-τ * i)))
  have hloc := (continuous_preIter r k).norm.continuousAt.eventually_lt_const hk
  have hnorm : ∀ᶠ v in 𝓝 u, ‖v‖ < ‖u‖ + 1 :=
    continuousAt_id.norm.eventually_lt_const (by simp)
  filter_upwards [hhead, hloc, hnorm] with v hv hkv hv'
  intro i
  by_cases he : i < max k N
  · exact (hv i he).le
  obtain ⟨hki, hNi⟩ := max_le_iff.mp (not_lt.mp he)
  have htail (w : U) (hw : ‖preIter r k w‖ < ρ k) :=
    dist_symm_iterate_leafParamOnRadii_le C.slow C.realizes C.tempered.le C.radius
      C.K_nonneg C.forward hw hki
  refine (dist_triangle_left _ _ _).trans ((add_le_add (htail u hk) (htail v hkv)).trans ?_)
  rw [← add_mul, ← mul_add]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl hv'.le) C.K_nonneg) (Real.exp_pos _).le).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hN i hNi).le (Real.exp_pos _).le)
  rw [mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add]
  exact le_of_eq (by congr 2; ring)

end General

variable [FiniteDimensional ℝ U] {Ψ : ℤ → OpenPartialHomeomorph (U × S) X}

/-- Closed backward tubes and parameter neighborhoods generate the same
neighborhoods at every point of the assembled graph. -/
theorem tubeTopology (C : FastCharts r₀ r T (fun i => Ψ i) ρ τ)
    (hi : Continuous T.symm)
    (hp : Continuous (leafParamOnRadii r T (fun i => Ψ i) ρ))
    (hinj : Function.Injective (leafParamOnRadii r T (fun i => Ψ i) ρ))
    (hC : ∀ n, ContDiff ℝ 1 (sys.h n)) (hθ : sys.theta < 1)
    (hdom : ∀ k : ℕ, ball 0 (ρ k) ⊆ (Ψ (-(k : ℤ))).source) :
    TubeTopology T τ (leafParamOnRadii r T (fun i => Ψ i) ρ) := by
  let P := leafParamOnRadii r T (fun i => Ψ i) ρ
  intro u
  refine ⟨?_, C.preimage_tube_mem hi hp u⟩
  intro W hw
  obtain ⟨k, R, hR, hpl⟩ := C.exists_tube_in_plaque u
  let φ := Ψ (-(k : ℤ))
  let read (y : X) := postIter r k (φ.symm (T.symm^[k] y)).1
  have hinv (y : X) (hy : y ∈ Tube T τ R (P u)) :
      T.symm^[k] y ∈ φ.target ∧ P (read y) = y := by
    obtain ⟨p, ⟨hpu, hpb⟩, he⟩ := hpl y hy
    change φ p = T.symm^[k] y at he
    have hs : p ∈ φ.source := hdom k (mem_ball_zero_iff.mpr hpb)
    have hpr : preIter r k (read y) = p.1 := by
      dsimp only [read]
      rw [← he, φ.left_inv hs, preIter_postIter]
    have hg : gpt r (-(k : ℤ)) p.1 = p :=
      Prod.ext rfl ((sys.mem_unstableSet_iff r _ _).mp hpu).symm
    have hb : ‖preIter r k (read y)‖ < ρ k := by
      rw [hpr, ← norm_gpt r (-(k : ℤ)), hg]
      exact hpb
    refine ⟨he ▸ φ.map_source hs, ?_⟩
    dsimp only [P]
    rw [leafParamOnRadii_eq_term C.slow C.realizes C.tempered.le hb, term, hpr, hg, he]
    exact T.right_inv.iterate k y
  obtain ⟨ht, he⟩ := hinv (P u) (fun i => by
    rw [dist_self]; exact (mul_pos hR (Real.exp_pos _)).le)
  have hr : read (P u) = u := hinj he
  have hc : ContinuousAt read (P u) :=
    (contDiff_postIter r hC hθ k).continuous.continuousAt.comp
      ((φ.continuousAt_symm ht).comp (hi.iterate k).continuousAt).fst
  obtain ⟨d, hd, hdw⟩ := Metric.mem_nhds_iff.mp (hc (show W ∈ 𝓝 (read (P u)) by rwa [hr]))
  refine ⟨min R (d / 2), lt_min hR (half_pos hd), fun y hy => ⟨read y, hdw ?_, ?_⟩⟩
  · rw [mem_ball, dist_comm]
    have hm : dist (P u) y ≤ min R (d / 2) := by simpa [P] using hy 0
    exact (hm.trans (min_le_right _ _)).trans_lt (half_lt_self hd)
  · exact (hinv y (fun i => (hy i).trans
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.exp_pos _).le))).2

end SmoothDynamics.Pesin.FastCharts
