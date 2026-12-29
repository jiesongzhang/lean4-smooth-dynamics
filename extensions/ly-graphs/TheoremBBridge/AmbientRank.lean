import TheoremBBridge.AmbientChart
import TheoremBBridge.AmbientCost

/-!
# Intrinsic multiplicity of the zero exponent

The definition uses both tangent growth tests. Thus the dimension is
independent of a flag or frame, and it is unchanged by time reversal.
-/

open SmoothDynamics.GrowthTransport
open MeasureTheory Filter Set Bundle Manifold ErgodicTheory.Entropy
open InvariantGraphs (Label)
open InvariantGraphs.TwoSided.Counting
open SmoothDynamics.GraphDimension SmoothDynamics.Frame
open scoped ENNReal NNReal

namespace LedrappierYoung

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))
local notation "TX(" d "," X ")" => (fun x : X => TangentSpace I(d) x)


/-- Almost sure rank of the pure zero subspace. -/
def CenterRank (d : ℕ) {X : Type} [MetricSpace X] [MeasurableSpace X]
    [ChartedSpace V(d) X] [RiemannianBundle TX(d,X)]
    (μ : Measure X) (T : X ≃ᵐ X) (m : ℕ) : Prop :=
  ∀ᵐ x ∂μ, ∃ W : Submodule ℝ (TangentSpace I(d) x), Module.finrank ℝ W = m ∧
    ∀ v, v ∈ W ↔ v = 0 ∨ HasRate (tangentNorm d T x v) 0 ∧
      HasRate (tangentNorm d T.symm x v) 0

variable {d : ℕ} {X : Type} [MetricSpace X] [MeasurableSpace X]
    [ChartedSpace V(d) X] [RiemannianBundle TX(d,X)]
    {μ : Measure X} {T : X ≃ᵐ X} {m n : ℕ}

theorem CenterRank.symm (H : CenterRank d μ T m) : CenterRank d μ T.symm m := by
  filter_upwards [H] with x hx
  obtain ⟨W, hw, he⟩ := hx
  exact ⟨W, hw, fun v => (he v).trans (or_congr_right and_comm)⟩

theorem NoZeroRate.centerRank (H : NoZeroRate d μ T) : CenterRank d μ T 0 := by
  filter_upwards [H] with x hx
  refine ⟨⊥, by simp, ?_⟩
  intro v
  rw [Submodule.mem_bot]
  exact ⟨Or.inl, fun h => h.elim id fun h' => by_contra fun hn => hx v hn h'.1⟩

variable [IsProbabilityMeasure μ]

theorem CenterRank.unique (H : CenterRank d μ T m) (H' : CenterRank d μ T n) : m = n := by
  obtain ⟨x, ⟨W, hw, he⟩, V, hv, hf⟩ := (H.and H').exists
  have h : W = V := by ext v; rw [he, hf]
  rw [← hw, ← hv, h]

variable {k : ℕ} {U : Set X} {lam : Fin k → ℝ}
    {W : ∀ x : X, Fin k → Submodule ℝ (TangentSpace I(d) x)}

omit [IsProbabilityMeasure μ] in
/-- The rank can be read from the given flag, with an empty sum when
there is no zero exponent. -/
theorem CenterRank.on_spectrum (H : CenterRank d μ T m) (S : TangentSpectrum μ T U lam W) :
    ∀ᵐ x ∂μ, (∑ j : Fin k with lam j = 0, Module.finrank ℝ (W x j)) = m := by
  classical
  filter_upwards [H,S.full] with x hx hxs
  obtain ⟨V, hv, hV⟩ := hx
  by_cases h : ∃ i, lam i = 0
  · obtain ⟨i, hi⟩ := h
    have hW : W x i = V := by
      ext v
      rw [(S.rates x hxs).test, hi, neg_zero, hV]
    have he : Finset.univ.filter (fun j : Fin k => lam j = 0) = {i} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hj => S.decreasing.injective (hj.trans hi.symm), fun hj => hj ▸ hi⟩
    rw [he, Finset.sum_singleton, hW, hv]
  have he : V = ⊥ := by
    refine bot_unique fun v hv => ?_
    rw [Submodule.mem_bot]
    by_contra hn
    have hz := ((hV v).mp hv).resolve_left hn
    obtain ⟨i, hi⟩ := (S.rates x hxs).forward v hn
    exact h ⟨i,tendsto_nhds_unique hi.2 hz.1.2⟩
  rw [← hv, he]
  push Not at h
  simp [h]

end LedrappierYoung
