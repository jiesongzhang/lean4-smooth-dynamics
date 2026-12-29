import PesinBridge.RecurrentSlices
import PesinBridge.PatchCover

/-!
# Fubini from finite packets on returning portions of transverse slices

It suffices to cover a fixed fraction of the returning transverse
mass in sum. The time, the packet list, and the charts may all vary.
The initial compact set is arbitrary. This is needed to rule out a
positive compact set invisible to the plaque volumes.
-/

open Filter MeasureTheory Set SmoothDynamics.Pesin
open scoped MeasureTheory NNReal ENNReal

namespace InvariantGraphs.FastBox

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} {f : X ≃ X} {t : ℝ} {k du : ℕ}
    (b : FastBox μ f t k du) {a l K δ β γ D J : ℝ} {s : E(du)}

/-- Only recurrent centers need transverse comparison. There are no
Jacobian estimates or conditional measures in this packing assumption. -/
def ReturnPacking (s : E(du)) (a l K δ β γ D : ℝ) : Prop :=
  ∀ C ⊆ b.A, IsCompact C → 0 < μ C → ∀ᵐ u ∂modelVol du,
    ∃ (m : ℕ) (θ : ℝ), 0 < θ ∧ ∀ᶠ n : ℕ in atTop,
      PacketCover du (k-du) a l K δ β γ D (modelVol (k-du))
        (b.label s '' (C ∩ b.π ⁻¹' {u})) m n
        (ENNReal.ofReal θ * modelVol (k-du)
          (b.ρ '' (C ∩ f.symm^[n] ⁻¹' C ∩ b.π ⁻¹' {u})))

/-- Horizontal slicing alone gives a null set of reference labels on
almost every fixed level. -/
theorem ae_label_null (hs : s ∈ b.B) {C : Set X} (hc : IsCompact C) (hsub : C ⊆ b.A)
    (hn : ∀ x, (μH[(du : ℝ)] : Measure X) (C ∩ FastLeaf f t x) = 0) :
    ∀ᵐ u ∂modelVol du, modelVol (k-du) (b.label s '' (C ∩ b.π ⁻¹' {u})) = 0 := by
  let E := (fun x => (b.π x, b.label s x)) '' C
  have hm : MeasurableSet E :=
    (hc.image_of_continuousOn ((b.cont_π.mono hsub).prodMk
      ((b.cont_label hs).mono hsub))).measurableSet
  have hz : ((modelVol du).prod (modelVol (k-du))) E = 0 := by
    rw [Measure.prod_apply_symm hm]
    apply (lintegral_eq_zero_iff (measurable_measure_prodMk_right hm)).2
    refine .of_forall fun v => measure_mono_null ?_ (b.horizontal_null hs hsub hn v)
    rintro u ⟨x, hx, he⟩
    exact ⟨x, ⟨hx, congrArg Prod.snd he⟩, congrArg Prod.fst he⟩
  filter_upwards [Measure.measure_ae_null_of_prod_null hz] with u hu
  refine measure_mono_null ?_ hu
  rintro _ ⟨x, ⟨hx, hπ⟩, rfl⟩
  exact ⟨x, hx, Prod.ext hπ rfl⟩

variable [IsProbabilityMeasure μ]

/-- A positive compact set with null plaque sections contradicts a
positive volume of returning centers on a fixed transverse level. -/
theorem null_of_return_packing (hf : MeasurePreserving f.symm μ μ) (hi : Continuous f.symm)
    (hvol : μ ≪ (μH[(k : ℝ)] : Measure X))
    (hs : s ∈ b.B) (hj : UniformPatches du (k-du) a l K δ β γ D J)
    (hp : b.ReturnPacking s a l K δ β γ D)
    {C : Set X} (hc : IsCompact C) (hsub : C ⊆ b.A)
    (hn : ∀ x, (μH[(du : ℝ)] : Measure X) (C ∩ FastLeaf f t x) = 0) : μ C = 0 := by
  by_contra hC
  obtain ⟨d, hd, hpos⟩ := b.recurrent_slices hf hi hvol hc hsub (pos_iff_ne_zero.mpr hC)
  apply hpos.ne'
  apply ae_iff.mp
  filter_upwards [b.ae_label_null hs hc hsub hn, hp C hsub hc (pos_iff_ne_zero.mpr hC)]
    with u hu hpack
  by_contra hfreq
  change ∃ᶠ n : ℕ in atTop, d ≤ (modelVol (k-du)).real
    (b.ρ '' (C ∩ f.symm^[n] ⁻¹' C ∩ b.π ⁻¹' {u})) at hfreq
  obtain ⟨m, θ, hθ, hh⟩ := hpack
  let U := b.label s '' (C ∩ b.π ⁻¹' {u})
  have hcu : IsCompact U := by
    have hc' : IsCompact (C ∩ b.π ⁻¹' {u}) := hc.of_isClosed_subset
      ((b.cont_π.mono hsub).preimage_isClosed_of_isClosed hc.isClosed isClosed_singleton)
      inter_subset_left
    exact hc'.image_of_continuousOn ((b.cont_label hs).mono (inter_subset_left.trans hsub))
  have hfq : ∃ᶠ n : ℕ in atTop, PacketCover du (k-du) a l K δ β γ D (modelVol (k-du))
      U m n (ENNReal.ofReal θ * ENNReal.ofReal d) := by
    apply (hfreq.and_eventually hh).mono
    rintro n ⟨hn, N, V, W, hv, hmass, hp', hW⟩
    refine ⟨N, V, W, hv, le_trans ?_ hmass, hp', hW⟩
    exact mul_le_mul_right ((ENNReal.ofReal_le_ofReal hn).trans ENNReal.ofReal_toReal_le) _
  have h := hj.volume_of_covers (modelVol (k-du)) hcu hfq
  have hz : modelVol (k-du) U = 0 := hu
  rw [hz, mul_zero] at h
  exact (mul_ne_zero (ENNReal.ofReal_pos.mpr hθ).ne' (ENNReal.ofReal_pos.mpr hd).ne')
    (nonpos_iff_eq_zero.mp h)

variable [CompactSpace X]

theorem fastFubini_of_return_packing (he : Ergodic f μ) (hi : Continuous f.symm)
    {L : ℝ≥0} (hl : LipschitzWith L f) (hvol : μ ≪ (μH[(k : ℝ)] : Measure X))
    (hs : s ∈ b.B) (hj : UniformPatches du (k-du) a l K δ β γ D J)
    (hp : b.ReturnPacking s a l K δ β γ D) :
    FastFubini μ f t du := by
  let e : X ≃ᵐ X := ⟨f, he.measurable, hi.measurable⟩
  have hf : MeasurePreserving f.symm μ μ := MeasurePreserving.symm e he.toMeasurePreserving
  have hlocal : FastFubini (μ.restrict b.A) f t du := by
    intro Z hZ hn
    rw [Measure.restrict_apply hZ]
    by_contra hpos
    obtain ⟨C, hC, hc, hpos'⟩ := (hZ.inter b.compactA.measurableSet).exists_lt_isCompact
      (pos_iff_ne_zero.mpr hpos)
    exact hpos'.ne' (b.null_of_return_packing hf hi hvol hs hj hp hc
      (hC.trans inter_subset_right) fun x => measure_mono_null
        (inter_subset_inter (hC.trans inter_subset_left) Subset.rfl) (hn x))
  apply hlocal.of_overlap he hi.measurable hl
  rintro ⟨S, hS, hnull, hfull⟩
  rw [Measure.restrict_apply hS] at hnull
  have hsub : b.A ⊆ S ∩ b.A ∪ Sᶜ := fun x hx => by
    by_cases h : x ∈ S
    · exact Or.inl ⟨h, hx⟩
    · exact Or.inr h
  exact b.pos.ne' (measure_mono_null hsub (measure_union_null hnull hfull))

end InvariantGraphs.FastBox
