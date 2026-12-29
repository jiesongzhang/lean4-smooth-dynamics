import TheoremBBridge.Spectrum

/-!
# Simultaneous endpoint tests

If a measurable test eventually succeeds almost everywhere, then
the two moving endpoints of a typical orbit pass the test simultaneously
at arbitrarily large times. The two observations need not be independent.
-/

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace LedrappierYoung.Excess

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f g : X → X} {P : ℕ → X → Prop}

theorem endpoints (hf : MeasurePreserving f μ μ) (hg : MeasurePreserving g μ μ)
    (hp : ∀ n, MeasurableSet {x | P n x})
    (he : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, P n x) :
    ∀ᵐ x ∂μ, ∃ᶠ n in atTop, P n (f^[n] x) ∧ P n (g^[n] x) := by
  let A := fun (n : ℕ) => ⋃ m ≥ n, {x | P m x}ᶜ
  have hm (n) : MeasurableSet (A n) := MeasurableSet.iUnion fun m =>
    MeasurableSet.iUnion fun _ => (hp m).compl
  have ha : Antitone A := by
    intro i j hij x hx
    obtain ⟨m,hm,hx⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨m, hij.trans hm, hx⟩
  have hz : μ (⋂ n, A n) = 0 := by
    apply measure_mono_null _ (ae_iff.mp he)
    intro x hx hx'
    obtain ⟨n,hn⟩ := eventually_atTop.mp hx'
    obtain ⟨m,hm,hx⟩ := mem_iUnion₂.mp (mem_iInter.mp hx n)
    exact hx (hn m hm)
  have hlim := tendsto_measure_iInter_atTop (μ := μ)
    (fun n => (hm n).nullMeasurableSet) ha ⟨0,measure_ne_top _ _⟩
  rw [hz] at hlim
  have hlim' : Tendsto (fun n => μ (A n) + μ (A n)) atTop (𝓝 0) := by
    simpa only [zero_add,Function.comp_apply] using hlim.add hlim
  suffices ∀ᵐ x ∂μ, ∀ N : ℕ, ∃ n ≥ N, P n (f^[n] x) ∧ P n (g^[n] x) from
    this.mono fun _ hx => frequently_atTop.mpr hx
  apply ae_all_iff.mpr
  intro N
  rw [ae_iff]
  apply nonpos_iff_eq_zero.mp
  refine ge_of_tendsto hlim' ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  refine le_trans (measure_mono ?_) ((measure_union_le
    (f^[n] ⁻¹' A n) (g^[n] ⁻¹' A n)).trans_eq ?_)
  · intro x hx
    by_cases h : P n (f^[n] x)
    · exact Or.inr (mem_iUnion₂.mpr ⟨n,le_rfl, fun h' => hx ⟨n,hn,h,h'⟩⟩)
    exact Or.inl (mem_iUnion₂.mpr ⟨n,le_rfl,h⟩)
  rw [(hf.iterate n).measure_preimage (hm n).nullMeasurableSet,
    (hg.iterate n).measure_preimage (hm n).nullMeasurableSet]

end LedrappierYoung.Excess
