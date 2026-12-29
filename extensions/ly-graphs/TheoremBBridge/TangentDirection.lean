import TheoremBBridge.CountingDirection
import TheoremBBridge.SpectralProfile
import LedrappierYoung.BothDirections

/-!
# Producing one direction of the counting argument from the derivative

A finite observation that is clear along fast pairs and contracts its
past need not be the original observation of the tangent flag. Rebuild
only the auxiliary disk formula for that observation. Its last label
is precisely its past on a conull set since the last cutoff is negative.
The local comparison of fast partitions then identifies that past with
the original terminal label.
-/

open MeasureTheory Metric Set Filter ErgodicTheory Bundle Manifold
open InvariantGraphs InvariantGraphs.TwoSided InvariantGraphs.TwoSided.Counting
open SmoothDynamics.FastLeaves SmoothDynamics.Subordinate SmoothDynamics.Frame
open scoped Matrix.Norms.L2Operator NNReal

namespace LedrappierYoung

open Recurrent

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {d k : ℕ} {U : Set X}
    {lam : Fin k → ℝ} {a : ℝ} {A : Label X}

section

variable {T : X ≃ X} {I : Type} [MeasurableSpace I] {w : X → I}
    {E : Fin k → X → Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    {rank : Finset (Fin k) → ℕ}

/-- The last positive index of a strictly decreasing list. -/
theorem last_positive_index (hs : StrictAnti lam) {q : ℕ}
    (hp : ∀ j, 0 < lam j ↔ j.val < q) (hq : q ≤ k) {j : Fin k}
    (hmin : IsLeast (range lam ∩ Ioi 0) (lam j)) : j.val + 1 = q := by
  have hj := (hp j).mp hmin.1.2
  by_cases hk : j.val + 1 < k
  · let i : Fin k := ⟨j.val + 1, hk⟩
    have hne : ¬ j.val + 1 < q := fun h =>
      (hs (show j < i from Nat.lt_succ_self _)).not_ge
        (hmin.2 ⟨mem_range_self _, (hp i).mpr h⟩)
    omega
  · have hlast := j.isLt
    -- The length bound is supplied by the flag in the terminal case.
    exact le_antisymm hj (by omega)

theorem DiskFormula.terminal_germ
    (H : DiskFormula μ T U lam E rank w) (hi : Continuous T.symm)
    (hs : StrictAnti lam) (hmin : IsLeast (range lam ∩ Ioi 0) a)
    (ha : FastPartition μ T a A) :
    ∃ G : Set X, (∀ᵐ x ∂μ, x ∈ G) ∧ SameGerm μ G A (past T w) := by
  obtain ⟨j, rfl⟩ := hmin.1.1
  have hj : 0 < lam j := hmin.1.2
  obtain ⟨q, τ, _, W, L, _, hp, hq, hβ, hcut, _, _, hW, _, _, _, _, _, hatom,
    hg, _⟩ := H
  have hlast := last_positive_index hs hp hq.2 hmin
  obtain ⟨b, hb, hb'⟩ := exists_between (hcut j hj).1
  have hf : FastPartition μ T (lam j) (L (j.val+1)) :=
    ⟨W, b, hW, (hβ.trans_le (le_max_left _ _)).trans hb, hb', (hg j hj _ hb hb').1,
      fun t ht ht' => contractsOnAtom_of_disk (hg j hj _ (hb.trans ht) ht').2⟩
  obtain ⟨G, hG, he⟩ := ha.agree hf hi
  refine ⟨G ∩ W, hG.and hW, ?_⟩
  filter_upwards [he, hW] with x hx hx'
  obtain ⟨r, hr, h⟩ := hx
  refine ⟨r, hr, fun y hy hxy => ?_⟩
  rw [h y hy.1 hxy, hlast, hatom q (by omega) le_rfl x hx' y hy.2]
  refine and_iff_left ?_
  refine mem_iff_exp_bound.mpr ⟨0, hq.1, diam (univ : Set X), diam_nonneg, ?_⟩
  refine .of_forall fun n => ?_
  rw [neg_zero, zero_mul, Real.exp_zero, mul_one]
  exact dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)

end

noncomputable section

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))
local notation "TX(" d "," X ")" => (fun x : X => TangentSpace I(d) x)

variable [ChartedSpace V(d) X] [IsManifold I(d) 1 X] [RiemannianBundle TX(d,X)]
    {T : X ≃ᵐ X} {W : ∀ x : X, Fin k → Submodule ℝ (TangentSpace I(d) x)}
    [IsContinuousRiemannianBundle V(d) TX(d,X)] [IsRiemannianManifold I(d) X]

/-- A compact window block and a test for every admissible observation.
No compatibility of the frame with a second time direction is required. -/
theorem counting_direction (ht : Ergodic T μ)
    (hf : ContMDiff I(d) I(d) 1 T) (hi : ContMDiff I(d) I(d) 1 T.symm)
    {α : ℝ} (hh : ChartHolder d T α) (hn : NoZeroRate d μ T)
    (hmin : ∀ᵐ x ∂μ, IsLeast
      ({c | ∃ v : TangentSpace I(d) x, v ≠ 0 ∧
        SmoothDynamics.GrowthTransport.HasRate (tangentNorm d T x v) c} ∩ Ioi 0) a)
    (ha : FastPartition μ T.toEquiv a A) :
    Direction μ T.toEquiv A := by
  obtain ⟨e, _, _, patches⟩ := choose_metric_patches (d := d) (X := X)
  obtain ⟨_, rates, _, _, Y, R⟩ := derivative_splitting e ht hf hi
  have S := R.tangent_spectrum hf hi
  obtain ⟨x, ⟨hx, hx'⟩, hzero⟩ := ((S.full.and hmin).and hn).exists
  have hs : IsLeast (range rates ∩ Ioi 0) a := by
    obtain ⟨v, hv, hv'⟩ := hx'.1.1
    obtain ⟨i, hi'⟩ := (S.rates x hx).forward v hv
    refine ⟨⟨⟨i, tendsto_nhds_unique hi'.2 hv'.2⟩, hx'.1.2⟩, ?_⟩
    rintro _ ⟨⟨j, rfl⟩, hj⟩
    obtain ⟨w, hw, hw', _⟩ := (S.rates x hx).realized j
    exact hx'.2 ⟨⟨w, hw, hw'⟩, hj⟩
  have hne (j) : rates j ≠ 0 := by
    obtain ⟨v, hv, h, _⟩ := (S.rates x hx).realized j
    exact fun he => hzero v hv (he ▸ h)
  obtain ⟨j, hj⟩ := hs.1.1
  have hp : ∃ i, 0 < rates i := ⟨j, hj.symm ▸ hs.1.2⟩
  obtain ⟨D, _, _, _, _, u, hP, hF, hu, hball⟩ :=
    Atlas.manifold_atlas patches hi (hh.inverse hf hi)
  obtain ⟨K, hK⟩ := generator_bound e hf hi
  rw [← inverse_generator e hf hi] at hF
  obtain ⟨L, _, _, p, _, _, hL, hN, hl, hj', hk, P', F'⟩ :=
    R.ambient_data hf.continuous hi.continuous hK hP hF hu hball
  have hb (x : X) (_ : x ∈ Y) : closedBall x (min u 1) ⊆ D x :=
    (closedBall_subset_closedBall (min_le_left _ _)).trans (hball x)
  have hmesh := HasMesh.of_bilipschitz hl hj' (isCompact_range hl.continuous).isBounded
  obtain ⟨q, τ, χ, t, idx, H⟩ := spectral_cuts R.strict hp hne (Real.log (max 1 (L:ℝ)))
  obtain ⟨β, hβ, hsmall⟩ := H.clearance_rate
  obtain ⟨i, hiq⟩ : ∃ i, i + 1 = q := ⟨q - 1, by have := H.count; omega⟩
  have hi' : i < q := by omega
  have htau : τ (i+1) < 0 := hiq.symm ▸ H.last
  have hχ := (max_lt_iff.mp (H.gap i hi')).1
  have hgap := (H.above i hi').trans (H.margin i hi')
  rw [H.rates i hi'] at hχ hgap
  obtain ⟨Z, r, b, n, hZ, hm, hr, hb', hw⟩ :=
    R.tube_windows ht (le_max_left _ _) hk P' F' (lt_min hu zero_lt_one) (min_le_right _ _)
      hb (idx i) hχ (H.faster i hi') (H.slower i hi') hgap htau (half_pos hβ)
  refine ⟨_, p, _, _, Z, r, β/2, b, n, β, hl, hj', hZ, hm, hr, half_pos hβ, hb',
    half_lt_self hβ, hw, ?_⟩
  intro w s hs' hc hd
  have H' := R.disk_formula ht (le_max_left _ _) hk P' F' (lt_min hu zero_lt_one)
    (min_le_right _ _) hb hL hN hmesh H hβ w.meas
    (BoundedBranches.of_finite _ _) hc hs' hd hsmall
  exact H'.terminal_germ hi.continuous R.strict hs ha

end
end LedrappierYoung
