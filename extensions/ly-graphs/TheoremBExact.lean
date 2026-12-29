import TheoremBSmooth
import TheoremBBridge.TerminalLaw
import TheoremBBridge.CountingExact

/-!
# Exact dimension and Theorem B in the hyperbolic case

Local addition is proved on each manifold separately, for terminal
dimensions coming from the tangent flags. The two directions need not
come from compatible charts. Afterwards only the scalar identities
for the two projected flags are used.
-/

open ErgodicTheory.Multifractal InvariantGraphs.TwoSided.Counting
open MeasureTheory Filter Set Bundle Manifold ErgodicTheory.Entropy
open InvariantGraphs SmoothDynamics.Frame SmoothDynamics.LocalDimension
open scoped ENNReal NNReal

namespace LedrappierYoung

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))
local notation "TX(" d "," X ")" => (fun x : X => TangentSpace I(d) x)

variable {n d : ℕ} {Y X : Type}
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
    [ChartedSpace V(n) Y] [IsManifold I(n) 1 Y] [RiemannianBundle TX(n,Y)]
    [IsContinuousRiemannianBundle V(n) TX(n,Y)] [IsRiemannianManifold I(n) Y]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [ChartedSpace V(d) X] [IsManifold I(d) 1 X] [RiemannianBundle TX(d,X)]
    [IsContinuousRiemannianBundle V(d) TX(d,X)] [IsRiemannianManifold I(d) X]
    {ν : Measure Y} {μ : Measure X} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {F : Y ≃ᵐ Y} {T : X ≃ᵐ X} {proj : Y → X} {α β : ℝ}

section OneSpace

variable {k l q r : ℕ} {U D : Set X} {lam : Fin k → ℝ} {ρ : Fin l → ℝ}
    {W : ∀ x : X, Fin k → Submodule ℝ (TangentSpace I(d) x)}
    {E : ∀ x : X, Fin l → Submodule ℝ (TangentSpace I(d) x)}
    {L A : ℕ → Label X} {δ ε : ℕ → ℝ}

/-- Addition of the final unstable and stable conditional dimensions.
If either positive list is empty, use the atomic alternative. -/
theorem UnstableFlag.exact_sum (G : UnstableFlag μ T U lam W q L δ)
    (H : UnstableFlag μ T.symm D ρ E r A ε)
    (S : TangentSpectrum μ T U lam W) (R : TangentSpectrum μ T.symm D ρ E)
    (ht : Ergodic T μ) (hf : ContMDiff I(d) I(d) 1 T) (hi : ContMDiff I(d) I(d) 1 T.symm)
    (hh : ChartHolder d T α) (hn : NoZeroRate d μ T) :
    InvariantGraphs.LedrappierYoung.Exact μ (δ q + ε r) := by
  have hd := G.profile.terminal_dimension
  have he := H.profile.terminal_dimension
  rcases G.direction_or_atoms S ht hf hi hh hn with h | h
  · rcases H.direction_or_atoms R (Ergodic.symm (e := T) ht) hi hf (hh.inverse hf hi)
      (hn.symm ht hf hi) with h' | h'
    · obtain ⟨_, hl⟩ := smooth_lipschitz hf
      obtain ⟨_, hl'⟩ := smooth_lipschitz hi
      exact h.exact h' ht hl hl' hd he
    · exact atomic_product h' hd he
  · exact atomic_product h hd he

/-- The ambient measure is exact dimensional with both final dimensions
realized by actual increasing flags. -/
theorem hyperbolic_exact_dimension (ht : Ergodic T μ)
    (hf : ContMDiff I(d) I(d) 1 T) (hi : ContMDiff I(d) I(d) 1 T.symm)
    (hh : ChartHolder d T α) (hn : NoZeroRate d μ T) :
    ∃ (k l q r : ℕ) (lam : Fin k → ℝ) (ρ : Fin l → ℝ) (U D : Set X)
      (W : ∀ x : X, Fin k → Submodule ℝ (TangentSpace I(d) x))
      (E : ∀ x : X, Fin l → Submodule ℝ (TangentSpace I(d) x))
      (L A : ℕ → Label X) (δ ε : ℕ → ℝ),
      TangentSpectrum μ T U lam W ∧ TangentSpectrum μ T.symm D ρ E ∧
      UnstableFlag μ T U lam W q L δ ∧ UnstableFlag μ T.symm D ρ E r A ε ∧
      InvariantGraphs.LedrappierYoung.Exact μ (δ q + ε r) := by
  obtain ⟨⟨_, _, _, _, _, _, _, S, _, G⟩, ⟨_, _, _, _, _, _, _, R, _, H⟩, _⟩ :=
    ledrappier_young_both ht hf hi hh hn
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, S, R, G, H,
    G.exact_sum H S R ht hf hi hh hn⟩

end OneSpace

variable {P : FactorFlag ν μ F.toEquiv T.toEquiv proj}
    {Q : FactorFlag ν μ F.symm.toEquiv T.symm.toEquiv proj}

theorem TangentComparison.exact_measures
    (hP : TangentComparison n d F T P) (hQ : TangentComparison n d F.symm T.symm Q)
    (he : Ergodic F ν) (ht : Ergodic T μ)
    (hF : ContMDiff I(n) I(n) 1 F) (hFi : ContMDiff I(n) I(n) 1 F.symm)
    (hf : ContMDiff I(d) I(d) 1 T) (hfi : ContMDiff I(d) I(d) 1 T.symm)
    (hu : ChartHolder n F β) (hb : ChartHolder d T α)
    (hn : NoZeroRate n ν F) (hn' : NoZeroRate d μ T) :
    InvariantGraphs.LedrappierYoung.Exact ν (P.up.δ P.q + Q.up.δ Q.q) ∧
    InvariantGraphs.LedrappierYoung.Exact μ (P.base.δ P.q + Q.base.δ Q.q) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, S, R, G, H, J, _, _, _, hd, _, _, hd'⟩ := hP
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, S', R', G', H', J', _, _, _, hv, _, _, hv'⟩ := hQ
  rw [hd, hv, hd', hv']
  simp only [J.last, J'.last]
  exact ⟨G.exact_sum G' S S' he hF hFi hu hn, H.exact_sum H' R R' ht hf hfi hb hn'⟩

/-- Hyperbolic case of Theorem B. The factor is a C¹ submersion and
both maps have locally Hölder derivative. -/
theorem theoremB_hyperbolic (he : Ergodic F ν) (hp : MeasurePreserving proj ν μ)
    (hF : ContMDiff I(n) I(n) 1 F) (hFi : ContMDiff I(n) I(n) 1 F.symm)
    (hf : ContMDiff I(d) I(d) 1 T) (hfi : ContMDiff I(d) I(d) 1 T.symm)
    (hproj : IsSubmersion I(n) I(d) 1 proj) (hfac : Function.Semiconj proj F T)
    (hu : ChartHolder n F β) (hb : ChartHolder d T α) (hn : NoZeroRate n ν F) :
    ∃ (P : FactorFlag ν μ F.toEquiv T.toEquiv proj)
      (Q : FactorFlag ν μ F.symm.toEquiv T.symm.toEquiv proj),
      TangentComparison n d F T P ∧ TangentComparison n d F.symm T.symm Q ∧
      (∀ i, 1 ≤ i → i ≤ P.q → 0 ≤ P.defect i) ∧ P.defect P.q = 0 ∧
      (∀ i, 1 ≤ i → i ≤ Q.q → 0 ≤ Q.defect i) ∧ Q.defect Q.q = 0 ∧
      lowerHD μ + ENNReal.ofReal (max P.gain Q.gain) ≤ lowerHD ν ∧
      InvariantGraphs.LedrappierYoung.Exact ν (P.up.δ P.q + Q.up.δ Q.q) ∧
      InvariantGraphs.LedrappierYoung.Exact μ (P.base.δ P.q + Q.base.δ Q.q) ∧
      measureDimH ν = measureDimH μ + ENNReal.ofReal P.gain + ENNReal.ofReal Q.gain := by
  obtain ⟨P, Q, hP, hQ⟩ := tangent_factors he hp hF hFi hf hfi hproj hfac hu hb hn
  have ht := hp.ergodic_of_ergodic_semiconj he T.measurable hfac
  have hz := hn.factor (F := F) he hp hF hFi hf hfi hproj hfac
  obtain ⟨hν, hμ⟩ := hP.exact_measures hQ he ht hF hFi hf hfi hu hb hn hz
  obtain ⟨ha, ha', hv, hv', hdim⟩ := theoremB P Q
  exact ⟨P, Q, hP, hQ, ha, ha', hv, hv', hdim, hν, hμ, (theoremB_exact P Q hν.1 hμ.1).1⟩

end LedrappierYoung
