import CenterEntropy

/-!
# The center formula from the two geometric finite flags

The two entropy formulas, their endpoint identifications and the
conditional dimensions are obtained by the independent finite-flag
theorem. We keep explicit the geometric mass comparisons, the
multiplicity and projection bounds and the local product assumption.
-/

open MeasureTheory Filter Set ErgodicTheory.Entropy
open SmoothDynamics.LocalDimension SmoothDynamics.GraphDimension
open scoped ENNReal Topology

namespace InvariantGraphs.Center

open LedrappierYoung

variable {Y : Type} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y] [StandardBorelSpace Y]
    {ν : Measure Y} [IsProbabilityMeasure ν] {F : Y ≃ Y} {B L : ℕ → Label Y}
    {χ ρ : ℕ → ℝ} {a c s : ℝ}

/-- Obtain both flag formulas from the geometric data. In the extremal
case the two fastest forward conditional dimensions differ by one. -/
theorem center_exact_of_geometry
    (G : GeometricBound.Geometry ν F L 3 χ)
    (J : GeometricBound.Geometry ν F.symm B 2 ρ)
    (hF : Ergodic F ν)
    (hn : ∀ i : ℕ, 1 ≤ i → i < 3 → (L (i+1)).alg ≤ (L i).alg)
    (hn' : (B 2).alg ≤ (B 1).alg)
    (hc : 0 < c) (hsep : 2 * c < a) (hs : 0 < s)
    (h₁ : χ 1 = a) (h₂ : χ 2 = a - c) (h₃ : χ 3 = c)
    (hρ₁ : 0 < ρ 1) (hρ : ρ 2 = s)
    (hks : ksEntropy ν F = ((a + c : ℝ) : EReal))
    (hksi : ksEntropy ν F.symm = (s : EReal))
    (hproj : flagEntropy ν F L 2 ≤ a)
    (hmult : ∀ i : ℕ, 1 ≤ i → i < 3 → ∀ u v : ℝ,
      (∀ᵐ y ∂ν, Exact ((L i).law ν y) u) →
      (∀ᵐ y ∂ν, Exact ((L (i+1)).law ν y) v) → v - u ≤ 1)
    (hsingle : ∃ S : Set Y, (∀ᵐ y ∂ν, y ∈ S) ∧ InjOn (B 1).l S)
    (hprod : ∀ u v : ℝ, (∀ᵐ y ∂ν, Exact ((L 3).law ν y) u) →
      (∀ᵐ y ∂ν, Exact ((B 2).law ν y) v) → ∀ᵐ y ∂ν, HasLocalDimension ν y (u + v))
    (hgain : ENNReal.ofReal 3 < lowerHD ν) :
    let h := flagEntropy ν F L 1
    let D := 3 + ((a - c)⁻¹ - a⁻¹) * (a - h)
    c ≤ h ∧ h < a ∧ Exact ν D ∧ 3 < D ∧ D ≤ 3 + c / a ∧
      (D = 3 + c / a ↔ h = c) ∧
      ∃ u v : ℝ, (∀ᵐ y ∂ν, Exact ((L 1).law ν y) u) ∧
        (∀ᵐ y ∂ν, Exact ((L 2).law ν y) v) ∧ (h = c ↔ v - u = 1) := by
  let e : Y ≃ᵐ Y := ⟨F, hF.measurable, GeometricBound.inverse_measurable hF.measurable⟩
  have hI : Ergodic F.symm ν := Ergodic.symm (e := e) hF
  have hχ : ∀ i : ℕ, 1 ≤ i → i ≤ 3 → 0 < χ i := by
    intro i hi hj
    rcases (show i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl
    · rw [h₁]
      linarith
    · rw [h₂]
      linarith
    · exact h₃.symm ▸ hc
  have hρ' : ∀ i : ℕ, 1 ≤ i → i ≤ 2 → 0 < ρ i := by
    intro i hi hj
    rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl
    · exact hρ₁
    · exact hρ.symm ▸ hs
  obtain ⟨δ, H⟩ := finite_flag G hF (by decide) hχ hn
  obtain ⟨ε, I⟩ := finite_flag J hI (by decide) hρ' (by
    intro i hi hj
    obtain rfl : i = 1 := by omega
    exact hn')
  have hL (i : ℕ) (hi : 1 ≤ i) (hj : i ≤ 3) : ∀ᵐ y ∂ν, Exact ((L i).law ν y) (δ i) :=
    H.exact.mono fun _ hy => hy i hi hj
  have hB : ∀ᵐ y ∂ν, Exact ((B 2).law ν y) (ε 2) :=
    I.exact.mono fun _ hy => hy 2 (by decide) le_rfl
  have hd₁ := hL 1 le_rfl (by decide)
  have hd₂ := hL 2 (by decide) (by decide)
  have hd₃ := hL 3 (by decide) le_rfl
  obtain ⟨hlo, hhi, hex, hg, hu, heq, hiff⟩ :=
    center_exact H I hc hsep hs h₁ h₂ h₃ hρ hks hksi hproj
      (hmult 1 le_rfl (by decide) _ _ hd₁ hd₂)
      (hmult 2 (by decide) (by decide) _ _ hd₂ hd₃)
      hsingle (hprod _ _ hd₃ hB) hgain
  exact ⟨hlo, hhi, hex, hg, hu, heq, _, _, hd₁, hd₂, hiff⟩

end InvariantGraphs.Center
