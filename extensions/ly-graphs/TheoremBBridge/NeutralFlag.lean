import TheoremBBridge.NeutralFormula
import LedrappierYoung.NeutralFormula

/-!
# Ledrappier–Young flags with arbitrary centre multiplicity

The derivative splitting retains all its exponents. In each direction,
the strictly positive exponents index the flag, and the terminal entropy
is the full KS entropy. The zero-entropy and hyperbolic cases reuse the
corresponding flags in `LedrappierYoung`.
-/

noncomputable section

open MeasureTheory ErgodicTheory ErgodicTheory.Entropy Bundle Manifold Set Filter
open InvariantGraphs InvariantGraphs.LedrappierYoung
open SmoothDynamics.Frame SmoothDynamics.GrowthTransport
open scoped Matrix.Norms.L2Operator Topology

namespace LedrappierYoung

open Recurrent

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))
local notation "TX(" d "," X ")" => (fun x : X => TangentSpace I(d) x)

variable {d k : ℕ} {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [ChartedSpace V(d) X] [IsManifold I(d) 1 X] [RiemannianBundle TX(d,X)]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ᵐ X}
    {a : Choice d X} {O : X → Set X} {B : ℝ} {U : Set X} {lam : Fin k → ℝ}
    {E : Fin k → X → Submodule ℝ V(d)} {rank : Finset (Fin k) → ℕ}

section

theorem RegularSplitting.neutral_manifold_disks
    (R : RegularSplitting μ T (gen a T) U k lam E rank)
    (P : MetricPatches a O B) (ht : Ergodic T μ)
    (hT : ContMDiff I(d) I(d) 1 T) (hi : ContMDiff I(d) I(d) 1 T.symm)
    {α : ℝ} (hh : ChartHolder d T.symm α)
    (hp : ∃ i, 0 < lam i) (hz : ∃ i, lam i = 0) :
    ∃ (m : ℕ) (w : X → ℕ × (Fin m → ℤ)), NeutralDiskFormula μ T.toEquiv U lam E rank w := by
  obtain ⟨D, p, g, L, M, u, hP, hF, hu, hball⟩ := Atlas.manifold_atlas P hi hh
  obtain ⟨K, hK⟩ := generator_bound a hT hi
  rw [← inverse_generator a hT hi] at hF
  exact R.neutral_subordinate_entropy_dimension ht hT.continuous hi.continuous hK hP hF hu hball hp hz


/-- The tangent transfer from `TangentFormula` uses the spectral gaps
and disk rates and applies equally to the positive terminal cutoff. -/
theorem RegularSplitting.neutral_tangent_flag (R : RegularSplitting μ T (gen a T) U k lam E rank)
    {I : Type} [MeasurableSpace I] {w : X → I} (hi : Continuous T.symm)
    (H : NeutralDiskFormula μ T.toEquiv U lam E rank w) :
    ∃ q L δ, UnstableFlag μ T U lam (fun x i => tangentBand a x (E i x)) q L δ := by
  obtain ⟨q, τ, β, Y, L, δ, hq, hqk, hβ, hcut, _, hm, hY, hs, hy, hn, ho, ht, _, hg,
    hzero, he, hsum, hb⟩ := H
  refine ⟨q, L, δ, hq, hqk.2, hzero, hn, ho, ht, ?_, he, ?_, ?_, hsum, ?_⟩
  · refine ⟨Y, hm, hY, hs, hy, fun j hj => ⟨_, hβ.trans_le (le_max_left _ _),
      (hcut j hj).1, fun v hv hv' => ?_⟩⟩
    filter_upwards [R.full, (hg j hj v hv hv').2] with x hx hd
    rw [R.tangent_rank x hx (Finset.Iic j)]
    exact hd
  · intro j hj
    obtain ⟨b, h, h'⟩ := exists_between (hcut j hj).1
    have hL : FastPartition μ T.toEquiv (lam j) (L (j.val+1)) :=
      ⟨Y, b, hY, hβ.trans (max_lt_iff.mp h).1, h', (hg j hj b h h').1,
        fun v hv hv' => contractsOnAtom_of_disk (hg j hj v (h.trans hv) hv').2⟩
    exact ⟨hL, fun _ hQ => hL.exact hQ hi
      (he.mono fun _ hx => hx _ (Nat.succ_pos j.val) ((hq j).mp hj))⟩
  · intro j hj
    obtain ⟨x, hx⟩ := R.full.exists
    obtain ⟨h, _, h'⟩ := (hb x hx).2.1 j hj
    refine ⟨h, fun y hy => ?_, h'⟩
    rw [rank_tangentBand]
    exact ((hb y hy).2.1 j hj).2.1
  · intro x hx
    dsimp only
    simp_rw [rank_tangentBand]
    let S := Finset.univ.filter (fun j => 0 < lam j)
    rw [R.tangent_rank x hx S, (R.band S).rank x hx |>.symm]
    exact (hb x hx).2.2


/-- A prescribed regular tangent splitting admits the entire positive
flag, including the intrinsic dimension and the equality criterion. -/
theorem RegularSplitting.general_flag
    (R : RegularSplitting μ T (gen a T) U k lam E rank)
    (P : MetricPatches a O B) (ht : Ergodic T μ)
    (hf : ContMDiff I(d) I(d) 1 T) (hi : ContMDiff I(d) I(d) 1 T.symm)
    {α : ℝ} (hh : ChartHolder d T α) :
    ∃ q L δ, UnstableFlag μ T U lam (fun x i => tangentBand a x (E i x)) q L δ := by
  have hg := hh.inverse hf hi
  rcases (ksEntropy_nonneg ht.toMeasurePreserving).eq_or_lt with hz | hp
  · obtain ⟨q, H⟩ := R.zero_flag P ht hf hi hg hz.symm
    exact ⟨q, _, _, H⟩
  have hpos := (R.both_signs P ht hf hi hh hp).1
  by_cases hzero : ∃ i, lam i = 0
  · obtain ⟨_, _, H⟩ := R.neutral_manifold_disks P ht hf hi hg hpos hzero
    exact R.neutral_tangent_flag hi.continuous H
  · obtain ⟨_, _, H⟩ := R.manifold_disks P ht hf hi hg hpos (not_exists.mp hzero)
    exact R.tangent_flag hi.continuous H

end

section

variable [IsContinuousRiemannianBundle V(d) TX(d,X)] [IsRiemannianManifold I(d) X]

/-- The forward entropy and exact conditional dimension formula without a
restriction on zero Lyapunov exponents. -/
theorem ledrappier_young_general (ht : Ergodic T μ)
    (hf : ContMDiff I(d) I(d) 1 T) (hi : ContMDiff I(d) I(d) 1 T.symm)
    {α : ℝ} (hh : ChartHolder d T α) :
    EntropyDimensionFormula d μ T := by
  obtain ⟨a, O, B, P⟩ := choose_metric_patches (d := d) (X := X)
  obtain ⟨k, lam, E, rank, U, R⟩ := derivative_splitting a ht hf hi
  obtain ⟨q, L, δ, H⟩ := R.general_flag P ht hf hi hh
  exact ⟨k, lam, U, _, q, L, δ, R.tangent_spectrum hf hi, H⟩

/-- Two flags with the same total entropy. The backward derivative
estimate follows from the forward one. -/
theorem ledrappier_young_two_sided_general (ht : Ergodic T μ)
    (hf : ContMDiff I(d) I(d) 1 T) (hi : ContMDiff I(d) I(d) 1 T.symm)
    {α : ℝ} (hh : ChartHolder d T α) :
    TwoSidedFormula d μ T :=
  ⟨ledrappier_young_general ht hf hi hh,
    ledrappier_young_general (T := T.symm) (Ergodic.symm (e := T) ht) hi hf (hh.inverse hf hi),
    ksEntropy_symm (T := T) ht.toMeasurePreserving⟩

end

end LedrappierYoung
