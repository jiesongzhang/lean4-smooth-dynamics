import TheoremBBridge.TangentDirection

/-!
# Both possibilities at the end of a tangent flag

A positive flag gives a counting direction. When the positive flag is
empty and there are no zero rates, the system is atomic and the
ambient and all conditional dimensions vanish.
-/

open MeasureTheory Metric Set Filter ErgodicTheory Bundle Manifold
open InvariantGraphs InvariantGraphs.TwoSided InvariantGraphs.TwoSided.Counting
open SmoothDynamics.FastLeaves SmoothDynamics.Frame SmoothDynamics.LocalDimension
open scoped Topology

namespace LedrappierYoung

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {d k q : ℕ} {U : Set X}
    {lam : Fin k → ℝ} {L : ℕ → Label X} {δ : ℕ → ℝ}

omit [CompactSpace X] [BorelSpace X] in
/-- A point mass has local dimension zero, whether or not it is isolated. -/
theorem atom_dimension {x : X} (h : 0 < μ {x}) : HasLocalDimension μ x 0 := by
  have hc {c : ℝ} (hc : 0 < c) : HasExponent (fun _ => c) 0 :=
    ⟨.of_forall fun _ => hc, Real.tendsto_log_nhdsGT_zero.const_div_atBot (Real.log c)⟩
  refine HasExponent.squeeze (hc (show 0 < μ.real {x} from
    ENNReal.toReal_pos h.ne' (measure_ne_top _ _))) (hc zero_lt_one) ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  exact ⟨measureReal_mono (singleton_subset_iff.mpr (mem_ball_self hr)), measureReal_le_one⟩

omit [CompactSpace X] [IsProbabilityMeasure μ] in
/-- A consistent disintegration cannot lose an atom at its own center. -/
theorem conditional_atom {x : X} (h : 0 < μ {x}) {σ : X → Measure X}
    (H : ConditionalLaw μ σ) : 0 < σ x {x} := by
  by_contra! hx
  apply h.ne'
  rw [← H.total _ (measurableSet_singleton x)]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [H.own] with z hz
  by_cases he : σ x = σ z
  · rw [← he]
    exact nonpos_iff_eq_zero.mp hx
  · exact measure_mono_null (show {x} ⊆ {y | ¬ σ y = σ z} from singleton_subset_iff.mpr he)
      (ae_iff.mp hz)

theorem atomic_product {A B : Label X} {a b : ℝ} (h : ∀ᵐ x ∂μ, 0 < μ {x})
    (ha : ∀ᵐ x ∂μ, HasLocalDimension (A.law μ x) x a)
    (hb : ∀ᵐ x ∂μ, HasLocalDimension (B.law μ x) x b) :
    InvariantGraphs.LedrappierYoung.Exact μ (a + b) := by
  have he : ∀ᵐ x ∂μ, HasLocalDimension μ x (a + b) := by
    filter_upwards [h, ha, hb] with x hx hxA hxB
    let : IsProbabilityMeasure (A.law μ x) := by unfold Label.law; infer_instance
    let : IsProbabilityMeasure (B.law μ x) := by unfold Label.law; infer_instance
    have h₁ : a = 0 := tendsto_nhds_unique hxA.2
      (atom_dimension (conditional_atom hx (A.disintegration μ))).2
    have h₂ : b = 0 := tendsto_nhds_unique hxB.2
      (atom_dimension (conditional_atom hx (B.disintegration μ))).2
    rw [h₁, h₂, zero_add]
    exact atom_dimension hx
  exact ⟨he, SmoothDynamicsErgodic.dimensions_of_exact he⟩

noncomputable section

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))
local notation "TX(" d "," X ")" => (fun x : X => TangentSpace I(d) x)

variable [ChartedSpace V(d) X] [IsManifold I(d) 1 X] [RiemannianBundle TX(d,X)]
    {T : X ≃ᵐ X} {W : ∀ x : X, Fin k → Submodule ℝ (TangentSpace I(d) x)}
    [IsContinuousRiemannianBundle V(d) TX(d,X)] [IsRiemannianManifold I(d) X]

/-- The dichotomy uses only the derivative and the single terminal label
of the given tangent flag. -/
theorem UnstableFlag.direction_or_atoms (G : UnstableFlag μ T U lam W q L δ)
    (S : TangentSpectrum μ T U lam W) (ht : Ergodic T μ)
    (hf : ContMDiff I(d) I(d) 1 T) (hi : ContMDiff I(d) I(d) 1 T.symm)
    {α : ℝ} (hh : ChartHolder d T α) (hn : NoZeroRate d μ T) :
    Direction μ T.toEquiv G.profile.terminalLabel ∨ ∀ᵐ x ∂μ, 0 < μ {x} := by
  by_cases hq : q = 0
  · right
    obtain ⟨e, _, _, P⟩ := choose_metric_patches (d := d) (X := X)
    obtain ⟨_, _, _, _, _, R⟩ := derivative_splitting e ht hf hi
    obtain ⟨x, ⟨hx, hx'⟩, hx₀⟩ := ((S.full.and R.full).and hn).exists
    refine (R.negative_atomic P ht hf hi hh fun i => ?_).1
    obtain ⟨v, hv, hr, _⟩ := (R.tangent_rates hf hi x hx').realized i
    obtain ⟨j, hj⟩ := (S.rates x hx).forward v hv
    rw [tendsto_nhds_unique hr.2 hj.2]
    have hle : lam j ≤ 0 := le_of_not_gt fun h => by
      have := (G.positive j).mp h
      omega
    exact lt_of_le_of_ne hle fun he => hx₀ v hv (he ▸ hj)
  left
  let j : Fin k := ⟨q-1, by have := G.length; omega⟩
  have hj : j.val + 1 = q := by simp only [j]; omega
  have hp := (G.positive j).mpr (by omega)
  have hterm : G.profile.terminalLabel = L (j.val+1) := by
    rw [FactorProfile.terminalLabel, ite_eq_right hq, hj]
    rfl
  rw [hterm]
  refine counting_direction ht hf hi hh hn ?_ (G.intrinsic j hp).1
  filter_upwards [S.full] with x hx
  obtain ⟨v, hv, hr, _⟩ := (S.rates x hx).realized j
  refine ⟨⟨⟨v, hv, hr⟩, hp⟩, ?_⟩
  rintro t ⟨⟨w, hw, hw'⟩, hpos⟩
  obtain ⟨l, hl⟩ := (S.rates x hx).forward w hw
  have he : t = lam l := tendsto_nhds_unique hw'.2 hl.2
  have hl' := (G.positive l).mp ((show 0 < t from hpos).trans_eq he)
  exact (S.decreasing.antitone (show l ≤ j from Fin.le_def.mpr (by omega))).trans_eq he.symm

end
end LedrappierYoung
