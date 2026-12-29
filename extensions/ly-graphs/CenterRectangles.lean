import CenterFromFlag
import TheoremBBridge.DiagonalDimension

/-!
# Center graphs with a common coding

A measurable equivariant section transports the probability and the KS
entropy. At the second forward cut, local fast atoms suffice for entropy
comparison. In reverse time, a cut above the inverse expansion bound
of the base makes every fast atom injective on the graph. The two-sided
coding supplies the ambient dimension identity.
-/

open MeasureTheory Filter Set ErgodicTheory.Entropy
open SmoothDynamics.LocalDimension SmoothDynamics.GraphDimension SmoothDynamics.FastLeaves
open scoped ENNReal NNReal Topology

namespace InvariantGraphs.Center

open InvariantGraphs.LedrappierYoung

variable {Y M : Type} [MetricSpace Y] [MetricSpace M] {F : Y ≃ Y} {f : M ≃ M}
    {π : Y → M} {φ : M → Y} {K : ℝ≥0} {t : ℝ}

/-- The inverse base has no nontrivial fast pairs at the cutoff t
when the inverse Lipschitz bound is at most exp t. -/
theorem trivial_inverse_leaf
    (hi : ∀ x y, dist (f.symm x) (f.symm y) ≤ Real.exp t * dist x y)
    {x y : M} (hy : y ∈ leaf f.symm t x) : x = y := by
  apply dist_le_zero.mp
  apply ge_of_tendsto' (weighted_dist_tendsto_zero hy)
  intro n
  change dist x y ≤ Real.exp (t * n) * dist (f^[n] x) (f^[n] y)
  induction n with
  | zero => simp
  | succ n ih =>
    have h := hi (f (f^[n] x)) (f (f^[n] y))
    rw [f.symm_apply_apply, f.symm_apply_apply] at h
    rw [Nat.cast_succ, mul_add, mul_one, Real.exp_add, mul_assoc,
      Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ih.trans (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le)

variable [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] [StandardBorelSpace Y]
    [MeasurableSpace M] [StandardBorelSpace M]
    {μ : Measure M} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
    {B L : ℕ → Label Y} {χ ρ : ℕ → ℝ} {a c u : ℝ}

omit [BorelSpace Y] [SecondCountableTopology Y] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
/-- Fast inverse atoms project to points and the section recovers
each typical point from its projection. -/
theorem inverse_injective (hπ : Function.Semiconj π F f) (hl : LipschitzWith K π)
    (hφ : MeasurePreserving φ μ ν) (hid : Function.LeftInverse π φ)
    (hi : ∀ x y, dist (f.symm x) (f.symm y) ≤ Real.exp t * dist x y)
    {A : Label Y}
    (hfast : ∃ S : Set Y, (∀ᵐ z ∂ν, z ∈ S) ∧
      ∀ z ∈ S, ∀ w ∈ S, A.l z = A.l w → w ∈ leaf F.symm t z) :
    ∃ W : Set Y, (∀ᵐ z ∂ν, z ∈ W) ∧ InjOn A.l W := by
  obtain ⟨S, hS, hs⟩ := hfast
  have hrange : ∀ᵐ z ∂ν, z ∈ range φ := by
    rw [← hφ.map_eq]
    exact ae_map_mem_range (hφ.measurable.measurableEmbedding hid.injective).measurableSet_range
      hφ.measurable.aemeasurable
  have hinv : Function.Semiconj π F.symm f.symm := by
    intro z
    apply f.injective
    rw [f.apply_symm_apply, ← hπ, F.apply_symm_apply]
  refine ⟨S ∩ range φ, hS.and hrange, ?_⟩
  rintro _ ⟨hx, x, rfl⟩ _ ⟨hy, y, rfl⟩ he
  have e := trivial_inverse_leaf hi (mapsTo_of_semiconj hinv hl (hs _ hx _ hy he))
  rw [hid x, hid y] at e
  exact congrArg φ e

/-- The center graph formula with the two multiplicity bounds and
strict gain as inputs. No partial entropy inequality, inverse singleton
partition, inverse entropy value or ambient dimension formula is assumed. -/
theorem center_exact_of_rectangles
    (G : GeometricBound.Geometry ν F L 3 χ)
    (J : GeometricBound.Geometry ν F.symm B 2 ρ)
    (hf : Ergodic f μ) (hF : Measurable F)
    (hφ : MeasurePreserving φ μ ν) (he : Function.Semiconj φ f F)
    (hid : Function.LeftInverse π φ) (hp : Measurable π)
    (hπ : Function.Semiconj π F f) (hl : LipschitzWith K π)
    (hn : ∀ i : ℕ, 1 ≤ i → i < 3 → (L (i+1)).alg ≤ (L i).alg)
    (hn' : (B 2).alg ≤ (B 1).alg)
    (hc : 0 < c) (hsep : 2 * c < a)
    (h₁ : χ 1 = a) (h₂ : χ 2 = a - c) (h₃ : χ 3 = c)
    (hρ₁ : 0 < ρ 1) (hρ : ρ 2 = a + c)
    (hbase : ksEntropy μ f = ((a + c : ℝ) : EReal))
    (A : Label M) (ho : ObservationData μ f A a)
    (hcut : FastProjection.AtCut ν μ F f (L 2) A u)
    (hi : ∀ x y, dist (f.symm x) (f.symm y) ≤ Real.exp t * dist x y)
    (hfast : ∃ S : Set Y, (∀ᵐ z ∂ν, z ∈ S) ∧
      ∀ z ∈ S, ∀ w ∈ S, (B 1).l z = (B 1).l w → w ∈ leaf F.symm t z)
    (hmult : ∀ i : ℕ, 1 ≤ i → i < 3 → ∀ v w : ℝ,
      (∀ᵐ y ∂ν, Exact ((L i).law ν y) v) →
      (∀ᵐ y ∂ν, Exact ((L (i+1)).law ν y) w) → w - v ≤ 1)
    (H : TwoSided.Coding ν F (L 3) (B 2))
    (hgain : ENNReal.ofReal 3 < lowerHD ν) :
    let h := flagEntropy ν F L 1
    let D := 3 + ((a - c)⁻¹ - a⁻¹) * (a - h)
    c ≤ h ∧ h < a ∧ Exact ν D ∧ 3 < D ∧ D ≤ 3 + c / a ∧
      (D = 3 + c / a ↔ h = c) ∧
      ∃ v w : ℝ, (∀ᵐ y ∂ν, Exact ((L 1).law ν y) v) ∧
        (∀ᵐ y ∂ν, Exact ((L 2).law ν y) w) ∧ (h = c ↔ w - v = 1) := by
  have hErg := hφ.ergodic_of_ergodic_semiconj hf hF he
  have hmp : MeasurePreserving π ν μ := by
    refine ⟨hp, ?_⟩
    rw [← hφ.map_eq, Measure.map_map hp hφ.measurable,
      show π ∘ φ = id from funext hid, Measure.map_id]
  have hks : ksEntropy ν F = ((a + c : ℝ) : EReal) := by
    rw [← hbase]
    exact le_antisymm
      (ksEntropy_le_of_isFactorMap ⟨hφ, hF, he.comp_eq⟩ hf.toMeasurePreserving
        hErg.toMeasurePreserving)
      (ksEntropy_le_of_isFactorMap ⟨hmp, hf.measurable, hπ.comp_eq⟩ hErg.toMeasurePreserving
        hf.toMeasurePreserving)
  let E : Y ≃ᵐ Y := ⟨F, hF, GeometricBound.inverse_measurable hF⟩
  have hksi : ksEntropy ν F.symm = ((a + c : ℝ) : EReal) :=
    (TwoSided.ksEntropy_symm (T := E) hErg.toMeasurePreserving).trans hks
  have hobs : ObservationData ν F (L 2) (flagEntropy ν F L 2) := by
    simp only [flagEntropy, dimProfile, ite_eq_right (by decide : (2 : ℕ) ≠ 0)]
    exact G.observations hErg (by decide) 2 (by decide) (by decide)
  have hcont : Continuous f.symm := LipschitzWith.continuous
    (K := ⟨Real.exp t, (Real.exp_pos _).le⟩) (LipschitzWith.of_dist_le_mul hi)
  have hproj := ObservationData.factor_le hErg.toMeasurePreserving hf.toMeasurePreserving
    hmp hπ hobs ho (hks.trans_ne (EReal.coe_ne_top _)) (hcut.observed hmp hπ hl hcont)
  rw [hks, hbase, sub_self, add_zero] at hproj
  exact center_exact_of_geometry G J hErg hn hn' hc hsep (by linarith) h₁ h₂ h₃ hρ₁ hρ
    hks hksi hproj hmult (inverse_injective hπ hl hφ hid hi hfast) (H.of_exact hErg) hgain

end InvariantGraphs.Center
