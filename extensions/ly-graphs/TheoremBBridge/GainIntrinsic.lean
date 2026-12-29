import TheoremBBridge.SpectralFactor

/-!
# Intrinsic terminal dimensions and the gain of a factor

Two tangent spectra over one system have the same set of rates. At
each common positive rate, the exact dimension of any fast partition
determines the corresponding entry of either flag. In particular the
final dimension depends only on the system. This gives independence
of the chosen comparison and additivity across a tower of factors.
-/

open MeasureTheory Filter Set Bundle Manifold ErgodicTheory.Entropy
open InvariantGraphs InvariantGraphs.SpectralOrder
open InvariantGraphs.LedrappierYoung
open scoped NNReal

namespace LedrappierYoung

noncomputable section

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))
local notation "TX(" d "," X ")" => (fun x : X => TangentSpace I(d) x)


section Spectrum

variable {d k l q r : ℕ} {X : Type}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [ChartedSpace V(d) X] [RiemannianBundle TX(d,X)]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ᵐ X}
    {lam : Fin k → ℝ} {ρ : Fin l → ℝ} {U D : Set X}
    {W : ∀ z : X, Fin k → Submodule ℝ (TangentSpace I(d) z)}
    {E : ∀ x : X, Fin l → Submodule ℝ (TangentSpace I(d) x)}
    {L A : ℕ → Label X} {δ ε : ℕ → ℝ}

omit [BorelSpace X] [CompactSpace X] in
theorem TangentSpectrum.rate_inclusion (S : TangentSpectrum μ T U lam W)
    (R : TangentSpectrum μ T D ρ E) : range lam ⊆ range ρ := by
  obtain ⟨x,hx,hx'⟩ := (S.full.and R.full).exists
  rintro _ ⟨i,rfl⟩
  obtain ⟨v,hv,hv',_⟩ := (S.rates x hx).realized i
  obtain ⟨j,hj⟩ := (R.rates x hx').forward v hv
  exact ⟨j,tendsto_nhds_unique hj.2 hv'.2⟩

omit [BorelSpace X] [CompactSpace X] in
theorem TangentSpectrum.range_eq (S : TangentSpectrum μ T U lam W)
    (R : TangentSpectrum μ T D ρ E) : range lam = range ρ :=
  Subset.antisymm (S.rate_inclusion R) (R.rate_inclusion S)

omit [RiemannianBundle TX(d,X)] in
/-- The conditional dimensions agree at every shared positive cutoff. -/
theorem UnstableFlag.dimension_at (G : UnstableFlag μ T U lam W q L δ)
    (H : UnstableFlag μ T D ρ E r A ε) {i : Fin k} {j : Fin l}
    (hi : 0 < lam i) (he : lam i = ρ j) :
    δ (i.val+1) = ε (j.val+1) := by
  have ha := G.intrinsic i hi
  have hb := H.intrinsic j (hi.trans_eq he)
  rw [←he] at hb
  obtain ⟨x,hx,hx'⟩ := ((ha.2 _ ha.1).and (hb.2 _ ha.1)).exists
  unfold Label.law at hx hx'
  obtain ⟨y,hy,hy'⟩ := (hx.1.and hx'.1).exists
  exact tendsto_nhds_unique hy.2 hy'.2

private theorem last_positive_entry (S : TangentSpectrum μ T U lam W)
    (G : UnstableFlag μ T U lam W q L δ) (hq : q ≠ 0) :
    ∃ i : Fin k, i.val+1 = q ∧ IsLeast (range lam ∩ Ioi 0) (lam i) := by
  let i : Fin k := ⟨q-1, by have := G.length; omega⟩
  have hi : i.val+1 = q := by simp only [i]; omega
  refine ⟨i,hi,⟨mem_range_self i,(G.positive i).mpr (by omega)⟩,?_⟩
  rintro _ ⟨⟨j,rfl⟩,hj⟩
  have hj' := (G.positive j).mp hj
  exact S.decreasing.antitone (show j ≤ i from Fin.le_def.mpr (by omega))

theorem UnstableFlag.terminal_unique (G : UnstableFlag μ T U lam W q L δ)
    (H : UnstableFlag μ T D ρ E r A ε) (S : TangentSpectrum μ T U lam W)
    (R : TangentSpectrum μ T D ρ E) : δ q = ε r := by
  have hrange := S.range_eq R
  by_cases hq : q = 0
  · by_cases hr : r = 0
    · rw [hq,hr,G.zero,H.zero]
    obtain ⟨j,_,hj⟩ := last_positive_entry R H hr
    obtain ⟨i,hi⟩ := hrange.symm ▸ (mem_range_self j : ρ j ∈ range ρ)
    have hp := (G.positive i).mp (lt_of_lt_of_eq hj.1.2 hi.symm)
    omega
  obtain ⟨i,hi,hmin⟩ := last_positive_entry S G hq
  rw [hrange] at hmin
  obtain ⟨j,hj⟩ := hmin.1.1
  have hp := (H.positive j).mp (lt_of_lt_of_eq hmin.1.2 hj.symm)
  obtain ⟨l,hl,hmin'⟩ := last_positive_entry R H (by omega)
  rw [← hi,← hl]
  exact G.dimension_at H hmin.1.2 (hmin.unique hmin')

end Spectrum

/-- The final unstable dimension of a system, as realized by a tangent
flag. No projection or comparison is part of this predicate. -/
def IsTerminalDimension (d : ℕ) {X : Type}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [ChartedSpace V(d) X] [RiemannianBundle TX(d,X)]
    (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X) (a : ℝ) : Prop :=
  ∃ (k : ℕ) (lam : Fin k → ℝ) (U : Set X)
    (W : ∀ x : X, Fin k → Submodule ℝ (TangentSpace I(d) x))
    (q : ℕ) (L : ℕ → Label X) (δ : ℕ → ℝ),
    TangentSpectrum μ T U lam W ∧ UnstableFlag μ T U lam W q L δ ∧ a = δ q

theorem IsTerminalDimension.unique {d : ℕ} {X : Type}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [ChartedSpace V(d) X] [RiemannianBundle TX(d,X)]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ᵐ X} {a b : ℝ}
    (ha : IsTerminalDimension d μ T a) (hb : IsTerminalDimension d μ T b) : a = b := by
  obtain ⟨_,_,_,_,_,_,_,S,G,rfl⟩ := ha
  obtain ⟨_,_,_,_,_,_,_,R,H,rfl⟩ := hb
  exact G.terminal_unique H S R

variable {n d : ℕ} {Y X : Type}
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
    [ChartedSpace V(n) Y] [IsManifold I(n) 1 Y] [RiemannianBundle TX(n,Y)]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [ChartedSpace V(d) X] [IsManifold I(d) 1 X] [RiemannianBundle TX(d,X)]
    {ν : Measure Y} {μ : Measure X} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {F : Y ≃ᵐ Y} {T : X ≃ᵐ X} {proj : Y → X}
    {P : FactorFlag ν μ F.toEquiv T.toEquiv proj}

theorem TangentComparison.terminal_dimensions (hP : TangentComparison n d F T P) :
    IsTerminalDimension n ν F (P.up.δ P.q) ∧ IsTerminalDimension d μ T (P.base.δ P.q) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,S,R,G,H,J,_,_,_,hδ,_,_,hε⟩ := hP
  simp only [hδ,hε,J.last]
  exact ⟨⟨_,_,_,_,_,_,_,S,G,rfl⟩,⟨_,_,_,_,_,_,_,R,H,rfl⟩⟩

/-- For fixed source and target systems the projecting maps can differ. -/
theorem TangentComparison.gain_unique {proj' : Y → X}
    {R : FactorFlag ν μ F.toEquiv T.toEquiv proj'}
    (hP : TangentComparison n d F T P) (hR : TangentComparison n d F T R) :
    P.gain = R.gain := by
  obtain ⟨hp,hq⟩ := hP.terminal_dimensions
  obtain ⟨hr,hs⟩ := hR.terminal_dimensions
  rw [← P.dimension_identity,← R.dimension_identity,hp.unique hr,hq.unique hs]

/-- A chain rule even when the direct comparison uses another factor
map between the two endpoint systems. -/
theorem TangentComparison.gain_comp {m : ℕ} {Z : Type}
    [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [CompactSpace Z]
    [ChartedSpace V(m) Z] [IsManifold I(m) 1 Z] [RiemannianBundle TX(m,Z)]
    {ρ : Measure Z} [IsProbabilityMeasure ρ] {U : Z ≃ᵐ Z}
    {f : X → Z} {g : Y → Z}
    {Q : FactorFlag μ ρ T.toEquiv U.toEquiv f}
    {R : FactorFlag ν ρ F.toEquiv U.toEquiv g}
    (hP : TangentComparison n d F T P) (hQ : TangentComparison d m T U Q)
    (hR : TangentComparison n m F U R) : R.gain = P.gain + Q.gain := by
  obtain ⟨hp,hp'⟩ := hP.terminal_dimensions
  obtain ⟨hq,hq'⟩ := hQ.terminal_dimensions
  obtain ⟨hr,hr'⟩ := hR.terminal_dimensions
  rw [← R.dimension_identity,← P.dimension_identity,← Q.dimension_identity,
    hp.unique hr,hp'.unique hq,hq'.unique hr']
  ring

end
end LedrappierYoung
