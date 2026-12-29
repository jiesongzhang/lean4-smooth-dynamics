import LedrappierYoung.TangentFormula

/-!
# Identifying simple tangent spectra from realized rates

A list of d distinct forward rates in dimension d determines both
time directions and all multiplicities. No invariant vector fields
are called for, nor a measurable choice of the vectors.
-/

open MeasureTheory Manifold Bundle Filter Module
open SmoothDynamics.Frame SmoothDynamics.GrowthTransport
open scoped Topology

namespace LedrappierYoung

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "TX(" d "," N ")" => (fun z : N => TangentSpace I(d) z)

/-- All the proposed rates occur as forward growth rates at typical points.
The vectors need not be given consistently as the base point varies. -/
def RatesRealized (d : ℕ) {X : Type} [MetricSpace X] [MeasurableSpace X]
    [ChartedSpace E(d) X] [RiemannianBundle TX(d,X)] (μ : Measure X) (T : X → X)
    (r : Fin d → ℝ) : Prop :=
  ∀ i, ∀ᵐ x ∂μ, ∃ v : TangentSpace I(d) x, v ≠ 0 ∧ HasRate (tangentNorm d T x v) (r i)

section Linear

variable {d k : ℕ} {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {W : Fin k → Submodule ℝ V}

private theorem rank_sum (hi : iSupIndep W) (ht : iSup W = ⊤) :
    ∑ i, finrank ℝ (W i) = finrank ℝ V := by
  have h := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hi ht
  have e := (LinearEquiv.ofBijective (DirectSum.coeLinearMap W) h).finrank_eq
  rwa [finrank_directSum] at e

private theorem rank_one (hi : iSupIndep W) (ht : iSup W = ⊤)
    (hW : ∀ i, W i ≠ ⊥) (hd : finrank ℝ V = k) (i : Fin k) : finrank ℝ (W i) = 1 := by
  have h := Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
    (f := fun _ : Fin k => 1) (g := fun j => finrank ℝ (W j))
    (fun j _ => Nat.one_le_iff_ne_zero.mpr (mt Submodule.finrank_eq_zero.mp (hW j)))
  exact (h.mp (by rw [rank_sum hi ht, hd]; simp) i (Finset.mem_univ i)).symm

private theorem index_inclusion {r : Fin d → ℝ} {lam : Fin k → ℝ}
    (hr : StrictAnti r) (hl : StrictAnti lam) (h : ∀ j, ∃ i, lam i = r j) :
    ∃ σ : Fin d → Fin k, StrictMono σ ∧ ∀ j, lam (σ j) = r j := by
  choose σ hσ using h
  refine ⟨σ, ?_, hσ⟩
  intro i j hij
  exact hl.lt_iff_gt.mp (by rw [hσ j, hσ i]; exact hr hij)

end Linear

variable {d k : ℕ} {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] [ChartedSpace E(d) X] [IsManifold I(d) 1 X]
    [RiemannianBundle TX(d,X)] {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ᵐ X}
    {r : Fin d → ℝ} {U : Set X} {lam : Fin k → ℝ}
    {W : ∀ x : X, Fin k → Submodule ℝ (TangentSpace I(d) x)}

omit [BorelSpace X] [CompactSpace X] [IsManifold I(d) 1 X] [IsProbabilityMeasure μ] in
theorem TangentRates.space_nonzero {x : X} {P : Fin k → Submodule ℝ (TangentSpace I(d) x)}
    (h : TangentRates d T x lam P) (i : Fin k) :
    P i ≠ ⊥ := by
  obtain ⟨v, hv, hf, hi⟩ := h.realized i
  exact (Submodule.ne_bot_iff _).mpr ⟨v, (h.test i v).mpr (.inr ⟨hf, hi⟩), hv⟩

omit [BorelSpace X] [CompactSpace X] [IsManifold I(d) 1 X] in
private theorem TangentSpectrum.index (S : TangentSpectrum μ T U lam W)
    (ha : StrictAnti r) (h : RatesRealized d μ T r) :
    ∃ σ : Fin d → Fin k, StrictMono σ ∧ ∀ j, lam (σ j) = r j := by
  refine index_inclusion ha S.decreasing fun j => ?_
  obtain ⟨x, hx, v, hv, hr⟩ := (S.full.and (h j)).exists
  obtain ⟨i, hi⟩ := (S.rates x hx).forward v hv
  exact ⟨i, tendsto_nhds_unique hi.2 hr.2⟩

variable [IsContinuousRiemannianBundle E(d) TX(d,X)]

/-- The number of distinct rates is at most the dimension. -/
theorem TangentSpectrum.card_le (S : TangentSpectrum μ T U lam W) : k ≤ d := by
  obtain ⟨x, hx⟩ := S.full.exists
  let e := ((SmoothDynamics.Frame.choose d X).e x).toLinearEquiv
  let : FiniteDimensional ℝ (TangentSpace I(d) x) := e.symm.finiteDimensional
  have H := S.rates x hx
  calc
    k = ∑ _ : Fin k, 1 := by simp
    _ ≤ ∑ i, finrank ℝ (W x i) := Finset.sum_le_sum fun i _ =>
      Nat.one_le_iff_ne_zero.mpr (mt Submodule.finrank_eq_zero.mp (H.space_nonzero i))
    _ = finrank ℝ (TangentSpace I(d) x) := rank_sum H.indep H.total
    _ = d := e.finrank_eq.trans finrank_euclideanSpace_fin

omit [IsProbabilityMeasure μ] in
/-- If the number of exponents equals the dimension then the entire
regular set has one-dimensional exponent spaces. -/
theorem TangentSpectrum.rank_one {P : ∀ x : X, Fin d → Submodule ℝ (TangentSpace I(d) x)}
    (S : TangentSpectrum μ T U r P) (x : X) (hx : x ∈ U) (i : Fin d) :
    finrank ℝ (P x i) = 1 := by
  let e := ((SmoothDynamics.Frame.choose d X).e x).toLinearEquiv
  let : FiniteDimensional ℝ (TangentSpace I(d) x) := e.symm.finiteDimensional
  have H := S.rates x hx
  exact LedrappierYoung.rank_one H.indep H.total H.space_nonzero
    (e.finrank_eq.trans finrank_euclideanSpace_fin) i

/-- Every listing of d distinct realized rates exhausts the spectrum. -/
theorem TangentSpectrum.card_eq (S : TangentSpectrum μ T U lam W)
    (ha : StrictAnti r) (h : RatesRealized d μ T r) : k = d := by
  obtain ⟨σ, hσ, _⟩ := S.index ha h
  exact Nat.le_antisymm S.card_le (by
    simpa using Fintype.card_le_of_injective σ hσ.injective)

omit [BorelSpace X] [CompactSpace X] [IsManifold I(d) 1 X] [IsContinuousRiemannianBundle E(d) TX(d,X)] in
/-- Uniqueness with the decreasing order convention on both lists. -/
theorem TangentSpectrum.list_eq {s : Fin d → ℝ}
    {P : ∀ x : X, Fin d → Submodule ℝ (TangentSpace I(d) x)}
    (S : TangentSpectrum μ T U s P) (ha : StrictAnti r) (h : RatesRealized d μ T r) : s = r := by
  obtain ⟨σ, hσ, he⟩ := S.index ha h
  rw [hσ.eq_id] at he
  exact funext he

/-- A prescribed simple spectrum and the one-dimensional multiplicity
bounds for the conditional dimension increments use the same flag. -/
theorem RiemannianFormula.simple_of_realized (H : RiemannianFormula d μ T)
    (ha : StrictAnti r) (h : RatesRealized d μ T r) :
    ∃ (U : Set X) (P : ∀ x : X, Fin d → Submodule ℝ (TangentSpace I(d) x)) (q : ℕ)
      (L : ℕ → InvariantGraphs.Label X) (δ : ℕ → ℝ),
      TangentSpectrum μ T U r P ∧ UnstableFlag μ T U r P q L δ ∧
        (∀ x ∈ U, ∀ i, finrank ℝ (P x i) = 1) := by
  obtain ⟨k, lam, V, P, q, L, δ, S, _, H'⟩ := H
  have hk := S.card_eq ha h
  subst k
  have hl := S.list_eq ha h
  subst lam
  exact ⟨V, P, q, L, δ, S, H', S.rank_one⟩

/-- Identify the tangent spectrum even before invoking an entropy formula. -/
theorem RatesRealized.simple_spectrum (h : RatesRealized d μ T r)
    (ha : StrictAnti r) (he : Ergodic T μ)
    (hf : ContMDiff I(d) I(d) 1 T) (hi : ContMDiff I(d) I(d) 1 T.symm) :
    ∃ (U : Set X) (P : ∀ x : X, Fin d → Submodule ℝ (TangentSpace I(d) x)),
      TangentSpectrum μ T U r P := by
  obtain ⟨k, lam, _, _, V, R⟩ := derivative_splitting (SmoothDynamics.Frame.choose d X) he hf hi
  have S := R.tangent_spectrum hf hi
  have hk := S.card_eq ha h
  subst k
  have hl := S.list_eq ha h
  subst lam
  exact ⟨V, _, S⟩

/-- No additional hypothesis on the growth of arbitrary vectors is needed. -/
theorem RatesRealized.noZeroRate (h : RatesRealized d μ T r) (ha : StrictAnti r)
    (hn : ∀ i, r i ≠ 0) (he : Ergodic T μ)
    (hf : ContMDiff I(d) I(d) 1 T) (hi : ContMDiff I(d) I(d) 1 T.symm) :
    NoZeroRate d μ T := by
  obtain ⟨_, _, S⟩ := h.simple_spectrum ha he hf hi
  filter_upwards [S.full] with x hx v hv hr
  obtain ⟨i, hi'⟩ := (S.rates x hx).forward v hv
  exact hn i (tendsto_nhds_unique hi'.2 hr.2)

/-- Realize the inverse list on the two-sided Oseledets spaces. The
forward-rate witnesses themselves need not have the opposite inverse rate. -/
theorem RatesRealized.inverse (h : RatesRealized d μ T r) (ha : StrictAnti r) (he : Ergodic T μ)
    (hf : ContMDiff I(d) I(d) 1 T) (hi : ContMDiff I(d) I(d) 1 T.symm) :
    RatesRealized d μ T.symm (fun i => -r i.rev) := by
  obtain ⟨_, _, S⟩ := h.simple_spectrum ha he hf hi
  intro i
  filter_upwards [S.full] with x hx
  obtain ⟨v, hv, _, hneg⟩ := (S.rates x hx).realized i.rev
  exact ⟨v, hv, hneg⟩

omit [IsContinuousRiemannianBundle E(d) TX(d,X)] [IsManifold I(d) 1 X] [RiemannianBundle TX(d,X)] in
/-- A test of the signs against a proposed positive count determines the flag length. -/
theorem UnstableFlag.length_of_signs {q p : ℕ} {L δ}
    (H : UnstableFlag μ T U lam W q L δ) (hp : p ≤ k)
    (hs : ∀ j, 0 < lam j ↔ j.val < p) : q = p := by
  have hq := H.length
  rcases lt_trichotomy q p with h | h | h
  · exact ((Nat.lt_irrefl q) ((H.positive ⟨q, h.trans_le hp⟩).mp
      ((hs ⟨q, h.trans_le hp⟩).mpr h))).elim
  · exact h
  · exact ((Nat.lt_irrefl p) ((hs ⟨p, h.trans_le hq⟩).mp
      ((H.positive ⟨p, h.trans_le hq⟩).mpr h))).elim

end LedrappierYoung
