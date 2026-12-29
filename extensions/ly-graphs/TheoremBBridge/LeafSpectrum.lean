import TheoremBBridge.GapControl
import LedrappierYoung.BothDirections
import LedrappierYoung.ZeroPast
import LedrappierYoung.Nonpositive

/-!
# The metric fast sets between consecutive tangent exponents

The next positive rate controls every backward-asymptotic pair above
a positive threshold. A threshold strictly above the entire spectrum
gives the point partition on a conull set. No regularity of a factor
map is used in these single-system results. When all rates are
nonpositive, zero entropy makes every positive-rate class trivial
on a common conull set. Zero rates are allowed throughout.
-/

open Filter Set MeasureTheory Metric ErgodicTheory ErgodicTheory.Entropy Bundle Manifold
open SmoothDynamics.FastLeaves SmoothDynamics.Frame SmoothDynamics.GrowthTransport
open scoped Matrix.Norms.L2Operator NNReal Topology

namespace LedrappierYoung

open Recurrent

variable {X : Type} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}

/-- The set of rates is kept separate from their enumeration. -/
structure LeafSpectrum (μ : Measure X) (T : X ≃ X) (Λ : Set ℝ) : Prop where
  improve : ∀ r t χ : ℝ, 0 < r → IsLeast (Λ ∩ Ici r) χ → r < χ → t < χ →
    ∀ᵐ x ∂μ, leaf T r x ⊆ leaf T t x
  above : ∀ r : ℝ, 0 < r → (∀ χ ∈ Λ, χ < r) →
    ∃ W : Set X, (∀ᵐ x ∂μ, x ∈ W) ∧ ∀ᵐ x ∂μ, ∀ y ∈ W, y ∈ leaf T r x → x = y

section

variable {k : ℕ} {lam : Fin k → ℝ} {T : X ≃ X} [BorelSpace X]

/-- The local estimates may be chosen independently for different gaps.
The zero-entropy alternative also handles a zero-dimensional manifold. -/
theorem leafSpectrum_of_control [CompactSpace X] [IsProbabilityMeasure μ]
    (ht : MeasurePreserving T μ μ) (hi : MeasurePreserving T.symm μ μ)
    {L : ℝ≥0} (hl : LipschitzWith L T) (hdec : StrictAnti lam)
    (hempty : (∀ j, lam j ≤ 0) → ksEntropy μ T = 0)
    (hc : ∀ (i : Fin k) (τ a b f : ℝ), 0 < τ → τ < a → a < lam i → lam i < b → b < f →
      (∀ j < i, f < lam j) → (∀ j > i, lam j < τ) →
      ∃ m, LocalControl μ T m τ a b f τ) :
    LeafSpectrum μ T (range lam) := by
  constructor
  · rintro r t χ hr ⟨⟨⟨i, rfl⟩, _⟩, hmin⟩ hχ ht'
    obtain ⟨a, ha, ha'⟩ := exists_between (max_lt hχ ht')
    obtain ⟨c, σ, f, _, hband, hl', hif⟩ :=
      faster_interval (i := i) (lam := lam) (t := lam i) fun _ h => hdec h
    obtain ⟨b, hb, hb'⟩ := exists_between hif
    have hfast (j) (hj : j < i) : f < lam j := by
      linarith only [hl', (hband j (Finset.mem_Iio.mpr hj)).1]
    have hslow (j) (hj : j > i) : lam j < r := by
      exact lt_of_not_ge fun h => (hdec hj).not_ge (hmin ⟨mem_range_self j, h⟩)
    obtain ⟨_, H⟩ := hc i r a b f hr (max_lt_iff.mp ha).1 ha' hb hb' hfast hslow
    exact H.improve (max_lt_iff.mp ha).2 (ha'.trans hif).le
  · intro r hr hall
    by_cases hp : ∃ i, 0 < lam i
    · obtain ⟨i, hpos⟩ := hp
      let j : Fin k := ⟨0, Nat.zero_lt_of_lt i.isLt⟩
      have hj : 0 < lam j := hpos.trans_le (hdec.antitone (Fin.le_def.mpr (Nat.zero_le _)))
      obtain ⟨_, _, u, _, hband, hlo, hu⟩ :=
        slower_interval (i := j) (lam := lam) (τ := lam j) fun _ h => hdec h
      obtain ⟨τ, hτ, hτ'⟩ := exists_between (max_lt hj hu)
      obtain ⟨a, ha, ha'⟩ := exists_between hτ'
      obtain ⟨b, hb, hb'⟩ := exists_between (hall _ (mem_range_self j))
      let s := max r (Real.log (max 1 (L : ℝ)))
      have hrs : r ≤ s := le_max_left _ _
      have hbs := hb'.le.trans hrs
      have hslow (l) (h : l > j) : lam l < τ := by
        linarith only [hlo, (hband l (Finset.mem_Ioi.mpr h)).2, (max_lt_iff.mp hτ).2]
      have hfast (l) (h : l < j) : s + 1 < lam l := (Nat.not_lt_zero _ h).elim
      obtain ⟨_, H⟩ := hc j τ a b (s+1) (max_lt_iff.mp hτ).1 ha ha' hb
        (hbs.trans_lt (lt_add_one _)) hfast hslow
      have hL : (L : ℝ) ≤ Real.exp s := (le_max_right _ _).trans
        ((Real.log_le_iff_le_exp (zero_lt_one.trans_le (le_max_left _ _))).mp (le_max_right _ _))
      have h := H.trivial (hτ'.trans (hb.trans hb')).le hb'.le
        (hrs.trans_lt (lt_add_one _)) hbs (lt_add_one _)
        (fun x y => (hl.dist_le_mul x y).trans (mul_le_mul_of_nonneg_right hL dist_nonneg))
      exact ⟨univ, .of_forall (fun _ => trivial), h.mono fun _ hx y _ => hx y⟩
    · obtain ⟨W, _, hW, _, hw⟩ := zero_entropy_fast_singletons ht hi
        (hempty fun i => le_of_not_gt fun h => hp ⟨i, h⟩)
      exact ⟨W, hW, hW.mono fun x hx y hy => hw x hx y hy r hr⟩

end

noncomputable section

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))
local notation "TX(" d "," X ")" => (fun x : X => TangentSpace I(d) x)

variable {d k : ℕ} [BorelSpace X] [CompactSpace X] [ChartedSpace V(d) X]
    [IsManifold I(d) 1 X] [RiemannianBundle TX(d,X)] [IsProbabilityMeasure μ]
    {T : X ≃ᵐ X} {U : Set X} {lam : Fin k → ℝ}
    {W : ∀ x : X, Fin k → Submodule ℝ (TangentSpace I(d) x)}
    [IsContinuousRiemannianBundle V(d) TX(d,X)] [IsRiemannianManifold I(d) X]

/-- Apply the moving-chart estimates to the spectrum of any given
tangent flag. The auxiliary frame need not be the one used for the flag. -/
theorem TangentSpectrum.leafSpectrum (S : TangentSpectrum μ T U lam W)
    (ht : Ergodic T μ) (hf : ContMDiff I(d) I(d) 1 T) (hi : ContMDiff I(d) I(d) 1 T.symm)
    {α : ℝ} (hh : ChartHolder d T α) :
    LeafSpectrum μ T.toEquiv (range lam) := by
  obtain ⟨a, _, _, P⟩ := choose_metric_patches (d := d) (X := X)
  obtain ⟨_, rates, _, _, _, R⟩ := derivative_splitting a ht hf hi
  have S' := R.tangent_spectrum hf hi
  obtain ⟨x, hx, hx'⟩ := (S.full.and S'.full).exists
  have heq : range lam = range rates := by
    apply Set.Subset.antisymm
    · rintro _ ⟨j, rfl⟩
      obtain ⟨v, hv, h, _⟩ := (S.rates x hx).realized j
      obtain ⟨l, hl⟩ := (S'.rates x hx').forward v hv
      exact ⟨l, tendsto_nhds_unique hl.2 h.2⟩
    · rintro _ ⟨l, rfl⟩
      obtain ⟨v, hv, h, _⟩ := (S'.rates x hx').realized l
      obtain ⟨j, hj⟩ := (S.rates x hx).forward v hv
      exact ⟨j, tendsto_nhds_unique hj.2 h.2⟩
  rw [heq]
  obtain ⟨_, _, _, _, _, u, hP, hF, hu, hball⟩ :=
    Atlas.manifold_atlas P hi (hh.inverse hf hi)
  obtain ⟨K, hK⟩ := generator_bound a hf hi
  rw [← inverse_generator a hf hi] at hF
  obtain ⟨_, _, _, _, _, _, hL, _, _, _, hk, P', F'⟩ :=
    R.ambient_data hf.continuous hi.continuous hK hP hF hu hball
  refine leafSpectrum_of_control ht.toMeasurePreserving (ht.toMeasurePreserving.symm T)
    hL R.strict ?_ ?_
  · exact R.nonpositive_entropy P ht hf hi hh
  · intro i τ v b f hτ ha ha' hb hb' hfast hslow
    exact ⟨_, (R.local_estimates ht (le_max_left _ _) hk P' F' (lt_min hu zero_lt_one)
      (min_le_right _ _) (fun x _ => (closedBall_subset_closedBall (min_le_left _ _)).trans
        (hball x)) i (hτ.trans (ha.trans ha')) hfast hslow ha ha' hb hb' hτ).control⟩

end
end LedrappierYoung
