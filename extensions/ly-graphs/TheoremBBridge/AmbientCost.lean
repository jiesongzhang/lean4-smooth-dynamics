import TheoremBBridge.AmbientTerminal
import TheoremBBridge.Spectrum

/-!
# A finite symbol at the terminal positive cut

Recover a recurrent tower at the prescribed least positive exponent.
Its finite refinement symbol provides the full cost. The intrinsic
dimension of the given flag applies to this auxiliary plaque as well.
-/

open MeasureTheory Metric Set Filter ErgodicTheory Bundle Manifold
open InvariantGraphs InvariantGraphs.TwoSided InvariantGraphs.TwoSided.Counting
open SmoothDynamics.FastLeaves SmoothDynamics.Subordinate SmoothDynamics.Frame
open scoped Matrix.Norms.L2Operator NNReal

namespace LedrappierYoung

open Recurrent ErgodicTheory.Entropy

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {d k : ℕ} {U : Set X}
    {lam : Fin k → ℝ}


noncomputable section

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))
local notation "TX(" d "," X ")" => (fun x : X => TangentSpace I(d) x)

variable [ChartedSpace V(d) X] [IsManifold I(d) 1 X] [RiemannianBundle TX(d,X)]
    {T : X ≃ᵐ X} {W : ∀ x : X, Fin k → Submodule ℝ (TangentSpace I(d) x)}
    [IsContinuousRiemannianBundle V(d) TX(d,X)] [IsRiemannianManifold I(d) X]



variable {q : ℕ} {L : ℕ → Label X} {δ : ℕ → ℝ}

theorem UnstableFlag.terminal_cost (G : UnstableFlag μ T U lam W q L δ)
    (F : TangentSpectrum μ T U lam W) (ht : Ergodic T μ)
    (hf : ContMDiff I(d) I(d) 1 T) (hi : ContMDiff I(d) I(d) 1 T.symm)
    {α : ℝ} (hh : ChartHolder d T α) (hn : ¬ NoZeroRate d μ T) :
    TerminalCost μ T.toEquiv (δ q) := by
  by_cases hq : q = 0
  · rw [hq, G.zero]
    apply TerminalCost.zero ht T.symm.measurable
    change ksEntropy μ T = 0
    rw [← G.endpoint, hq]
    exact EReal.coe_zero
  let j : Fin k := ⟨q-1, by have := G.length; omega⟩
  have hj : j.val + 1 = q := by simp only [j]; omega
  have hp := (G.positive j).mpr (by omega)
  let a := lam j
  have hmin : ∀ᵐ x ∂μ, IsLeast
      ({c | ∃ v : TangentSpace I(d) x, v ≠ 0 ∧
        SmoothDynamics.GrowthTransport.HasRate (tangentNorm d T x v) c} ∩ Ioi 0) a := by
    filter_upwards [F.full] with x hx
    obtain ⟨v, hv, hr, _⟩ := (F.rates x hx).realized j
    refine ⟨⟨⟨v, hv, hr⟩, hp⟩, ?_⟩
    rintro t ⟨⟨w, hw, hw'⟩, hpos⟩
    obtain ⟨l, hl⟩ := (F.rates x hx).forward w hw
    have he : t = lam l := tendsto_nhds_unique hw'.2 hl.2
    have hl' := (G.positive l).mp ((show 0 < t from hpos).trans_eq he)
    exact (F.decreasing.antitone (show l ≤ j from Fin.le_def.mpr (by omega))).trans_eq he.symm
  have hdim := (G.intrinsic j hp).2
  rw [hj] at hdim
  obtain ⟨e, _, _, patches⟩ := choose_metric_patches (d := d) (X := X)
  obtain ⟨_, rates, _, _, Y, R⟩ := derivative_splitting e ht hf hi
  have S := R.tangent_spectrum hf hi
  obtain ⟨x, hx, hx'⟩ := (S.full.and hmin).exists
  have hs : IsLeast (range rates ∩ Ioi 0) a := by
    obtain ⟨v, hv, hv'⟩ := hx'.1.1
    obtain ⟨i, hi'⟩ := (S.rates x hx).forward v hv
    refine ⟨⟨⟨i, tendsto_nhds_unique hi'.2 hv'.2⟩, hx'.1.2⟩, ?_⟩
    rintro _ ⟨⟨j, rfl⟩, hj⟩
    obtain ⟨w, hw, hw', _⟩ := (S.rates x hx).realized j
    exact hx'.2 ⟨⟨w, hw, hw'⟩, hj⟩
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

  have hz : ∃ i, rates i = 0 := by
    by_contra! he
    exact hn (S.noZeroRate_iff.mpr he)
  have hmesh := HasMesh.of_bilipschitz hl hj' (isCompact_range hl.continuous).isBounded
  obtain ⟨r, τ, χ, t, idx, H⟩ := neutral_cuts R.strict hp hz (Real.log (max 1 (L:ℝ)))
  obtain ⟨β, hβ, hsmall⟩ := H.clearance_rate
  obtain ⟨w, s, hs', hw, hbr, hc, hd⟩ :=
    R.neutral_clear_observation ht (le_max_left _ _) hk P' F' (lt_min hu zero_lt_one)
      (min_le_right _ _) hb hL hN hl hj' H hβ
  obtain ⟨z,hz⟩ := hz
  obtain ⟨v,hv,hv'⟩ := H.center_margin R.strict hz
  have hn' := R.neutral_refinements ht (le_max_left _ _) hk P' F' (lt_min hu zero_lt_one)
    (min_le_right _ _) hb hL hl hj' z hz hv' (H.last.trans hv) hv
  obtain ⟨_, U', A', _, _, hA, hδ, _, hdisc⟩ :=
    R.neutral_disk_flag ht (le_max_left _ _) hk P' F' (lt_min hu zero_lt_one)
      (min_le_right _ _) hb hL hN hmesh H hβ hw hbr hc hs' hd hn'
  obtain ⟨P, hpr⟩ := hA.common ht.measurable hw hbr
  refine ⟨A' r, P, _, hpr r le_rfl, hδ.observations r H.count le_rfl, hδ.endpoint, ?_⟩
  obtain ⟨i, hiq⟩ : ∃ i, i + 1 = r := ⟨r - 1, by have := H.count; omega⟩
  have hlt : i < r := by omega
  have he : χ (i+1) = a := by
    rw [H.rates i hlt]
    refine le_antisymm ?_ (hs.2 ⟨mem_range_self _, (H.positives _).mpr
      ((H.indices i hlt).trans_lt hlt)⟩)
    refine (R.strict.antitone ?_).trans_eq hj
    rw [Fin.le_def, H.indices i hlt]
    have h := (H.positives j).mp (hj.symm ▸ hs.1.2)
    omega
  rw [← hiq]
  have hgap := max_lt (hsmall _ hlt) (max_lt_iff.mp (H.gap _ hlt)).2
  obtain ⟨b, hb₁, hb₂⟩ := exists_between hgap
  have hfast : FastPartition μ T.toEquiv a (A' (i+1)) := by
    rw [← he]
    exact ⟨U', b, hA.full, hβ.trans (max_lt_iff.mp hb₁).1, hb₂, (hdisc i hlt b hb₁ hb₂).1,
      fun v hv hv' => contractsOnAtom_of_disk (hdisc i hlt v (hb₁.trans hv) hv').2⟩
  exact TwoSided.at_center ((hdim _ hfast).mono fun _ hx => hx.1)

end
end LedrappierYoung
