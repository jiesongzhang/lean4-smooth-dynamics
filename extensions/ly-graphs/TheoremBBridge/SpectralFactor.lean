import TheoremBBridge.ProjectedProfile

/-!
# A factor flag built from two tangent flags

The comparison uses only inclusion of the spectra and a Lipschitz
semiconjugacy, together with the single-system gap conclusion on the
base. No relative disintegration or joint partition is an input.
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

variable {n d k l q r : ℕ} {Y X : Type}
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
    [ChartedSpace V(n) Y] [IsManifold I(n) 1 Y] [RiemannianBundle TX(n,Y)]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [ChartedSpace V(d) X] [IsManifold I(d) 1 X] [RiemannianBundle TX(d,X)]
    {ν : Measure Y} {μ : Measure X} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {F : Y ≃ᵐ Y} {T : X ≃ᵐ X} {proj : Y → X} {K : ℝ≥0}
    {lam : Fin k → ℝ} {ρ : Fin l → ℝ} {U : Set Y} {D : Set X}
    {W : ∀ z : Y, Fin k → Submodule ℝ (TangentSpace I(n) z)}
    {E : ∀ x : X, Fin l → Submodule ℝ (TangentSpace I(d) x)}
    {L : ℕ → Label Y} {A : ℕ → Label X} {δ ε : ℕ → ℝ}

namespace UnstableFlag
omit [IsManifold I(n) 1 Y] [RiemannianBundle TX(n,Y)] [IsManifold I(d) 1 X] [RiemannianBundle TX(d,X)]

theorem alignment (G : UnstableFlag ν F U lam W q L δ)
    (H : UnstableFlag μ T D ρ E r A ε)
    (hu : StrictAnti lam) (hd : StrictAnti ρ) (hs : ∀ j, ∃ i, lam i = ρ j) :
    Aligns ρ r q (speed lam) := by
  refine ⟨hd, H.length, H.positive, speed_pos G.length G.positive, speed_dec G.length hu, ?_⟩
  intro j hj
  obtain ⟨i, h⟩ := hs j
  have hi := (G.positive i).mp (hj.trans_eq h.symm)
  exact ⟨i.val + 1, Nat.succ_pos _, hi, (speed_succ lam i.val i.isLt).trans h⟩

/-- Positive projected mass at every positive master level. -/
theorem projects (G : UnstableFlag ν F U lam W q L δ)
    (H : UnstableFlag μ T D ρ E r A ε)
    (hb : MeasurePreserving T μ μ) (hp : MeasurePreserving proj ν μ)
    (h : Function.Semiconj proj F T) (hl : LipschitzWith K proj) (hi : Continuous T.symm)
    (S : LeafSpectrum μ T.toEquiv (range ρ)) (J : Aligns ρ r q (speed lam))
    (i : ℕ) (hi₀ : 1 ≤ i) (hi₁ : i ≤ q) :
    ∀ᵐ z ∂ν, 0 < ((L i).law ν z).real
      {w | ((H.aligned hb J).label i).l (proj w) = ((H.aligned hb J).label i).l (proj z)} := by
  have hc := J.pos i hi₀ hi₁
  have hfast : FastPartition ν F.toEquiv (speed lam i) (L i) := by
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i-1, by omega⟩
    have hj := Nat.lt_of_succ_le (hi₁.trans G.length)
    rw [speed_succ lam j hj]
    exact (G.intrinsic ⟨j, hj⟩ ((G.positive _).mpr hi₁)).1
  change ∀ᵐ z ∂ν, 0 < ((L i).law ν z).real
    {w | (level A (index J.strict (speed lam) i)).l (proj w) =
      (level A (index J.strict (speed lam) i)).l (proj z)}
  rcases index_cases J.strict (speed lam) hi₀ with ⟨he, he'⟩ | ⟨j, he, hj⟩
  · rw [he]
    exact S.observed_point hp h hl hi hc hfast he'
  · rw [he, level, ite_eq_right (Nat.succ_ne_zero _)]
    exact S.observed hp h hl hi hc hfast hj (H.intrinsic j (hc.trans_le hj.1.2)).1

/-- All entries (including repetitions) are the original entropies and
conditional dimensions evaluated at their respective spectral indices. -/
def factor (G : UnstableFlag ν F U lam W q L δ)
    (H : UnstableFlag μ T D ρ E r A ε)
    (hf : MeasurePreserving F ν ν) (hb : MeasurePreserving T μ μ)
    (hp : MeasurePreserving proj ν μ) (h : Function.Semiconj proj F T)
    (hl : LipschitzWith K proj) (hi : Continuous T.symm)
    (S : LeafSpectrum μ T.toEquiv (range ρ)) (J : Aligns ρ r q (speed lam)) :
    FactorFlag ν μ F.toEquiv T.toEquiv proj where
  up_inv := hf
  base_inv := hb
  factor := hp
  intertwines := h
  L := K
  lip := hl
  q := q
  χ := speed lam
  pos := J.pos
  dec := J.dec
  up := G.profile
  base := H.aligned hb J
  observed := G.projects H hb hp h hl hi S J

end UnstableFlag

/-- A witness identifying every entry of the abstract comparison with
an actual Oseledets exponent, increasing label and conditional dimension.
The base entry is the last exponent at least as large as the upper
threshold. Repetition changes neither partial entropy nor dimension. -/
def TangentComparison (n d : ℕ) {Y X : Type}
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
    [ChartedSpace V(n) Y] [IsManifold I(n) 1 Y] [RiemannianBundle TX(n,Y)]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [ChartedSpace V(d) X] [IsManifold I(d) 1 X] [RiemannianBundle TX(d,X)]
    {ν : Measure Y} {μ : Measure X} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (F : Y ≃ᵐ Y) (T : X ≃ᵐ X) {proj : Y → X}
    (P : FactorFlag ν μ F.toEquiv T.toEquiv proj) : Prop :=
  ∃ (k l : ℕ) (lam : Fin k → ℝ) (ρ : Fin l → ℝ) (U : Set Y) (D : Set X)
    (W : ∀ z : Y, Fin k → Submodule ℝ (TangentSpace I(n) z))
    (E : ∀ x : X, Fin l → Submodule ℝ (TangentSpace I(d) x))
    (r : ℕ) (L : ℕ → Label Y) (A : ℕ → Label X) (δ ε : ℕ → ℝ)
    (_ : TangentSpectrum ν F U lam W) (_ : TangentSpectrum μ T D ρ E)
    (_ : UnstableFlag ν F U lam W P.q L δ) (_ : UnstableFlag μ T D ρ E r A ε)
    (J : Aligns ρ r P.q P.χ),
    P.χ = speed lam ∧ P.up.label = L ∧ P.up.h = flagEntropy ν F.toEquiv L ∧ P.up.δ = δ ∧
    P.base.label = (fun i => UnstableFlag.level A (index J.strict P.χ i)) ∧
    P.base.h = (fun i => flagEntropy μ T.toEquiv A (index J.strict P.χ i)) ∧
    P.base.δ = (fun i => ε (index J.strict P.χ i))

theorem UnstableFlag.factor_realized
    (R : TangentSpectrum ν F U lam W) (B : TangentSpectrum μ T D ρ E)
    (G : UnstableFlag ν F U lam W q L δ) (H : UnstableFlag μ T D ρ E r A ε)
    (hf : MeasurePreserving F ν ν) (hb : MeasurePreserving T μ μ)
    (hp : MeasurePreserving proj ν μ) (h : Function.Semiconj proj F T)
    (hl : LipschitzWith K proj) (hi : Continuous T.symm)
    (S : LeafSpectrum μ T.toEquiv (range ρ)) (J : Aligns ρ r q (speed lam)) :
    TangentComparison n d F T (G.factor H hf hb hp h hl hi S J) :=
  ⟨k, l, lam, ρ, U, D, W, E, r, L, A, δ, ε, R, B, G, H, J,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end
end LedrappierYoung
