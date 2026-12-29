import TheoremBBridge.GeneralLiftEntropy
import TheoremBBridge.EntropyCut

/-!
# A measurable refinement for any invariant extension

No global section is selected. The law of the coarse label upstairs
projects to the base conditional. Transporting it by the leafwise
inverse of the projection therefore gives exactly the probability
used to distinguish different lifts of the same base atom in §4.
-/

open Filter MeasureTheory MeasurableSpace ProbabilityTheory Set
open SmoothDynamics.ConditionalPlaques SmoothDynamics.ConditionalTransport
open SmoothDynamics.ConditionalTower SmoothDynamics.FastLeaves
open scoped NNReal

namespace InvariantGraphs

variable {M N Y B : Type} [MetricSpace M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] [MetricSpace N] [CompactSpace N]
    [MeasurableSpace N] [BorelSpace N]
    [mY : MeasurableSpace Y] [StandardBorelSpace Y]
    [mB : MeasurableSpace B] [StandardBorelSpace B]
    {μ : Measure M} [IsProbabilityMeasure μ] {ν : Measure N} [IsProbabilityMeasure ν]
    {a : M → Y} {b : N → B} {f : M ≃ M} {F : N ≃ N} {proj : N → M} {t : ℝ}

omit [IsProbabilityMeasure ν] in
/-- One jointly Borel inverse on the entire fast leaf through each
typical point, with a common measurable set of good centers. -/
theorem measurable_leaf_inverse (hpr : Continuous proj) (hF : Continuous F.symm)
    (hbij : ∀ᵐ z ∂ν, BijOn proj (FastLeaf F t z) (FastLeaf f t (proj z))) :
    ∃ (Z : Set N) (L : N → M → N), MeasurableSet Z ∧ (∀ᵐ z ∂ν, z ∈ Z) ∧
      Measurable (Function.uncurry L) ∧ ∀ z ∈ Z,
        BijOn proj (FastLeaf F t z) (FastLeaf f t (proj z)) ∧
        ∀ y ∈ FastLeaf f t (proj z), L z y ∈ FastLeaf F t z ∧ proj (L z y) = y := by
  obtain ⟨C, hC, hm, hn⟩ := exists_measurable_superset_of_null (ae_iff.mp hbij)
  have hb (z : N) (hz : z ∈ Cᶜ) : BijOn proj (FastLeaf F t z) (FastLeaf f t (proj z)) :=
    Classical.byContradiction fun h => hz (hC h)
  let D (z : N) := {w | z ∈ Cᶜ ∧ w ∈ FastLeaf F t z}
  have hd : MeasurableSet {p : N × N | p.2 ∈ D p.1} := by
    simp only [D, mem_ofPred_eq, fastLeaf_eq]
    exact (hm.compl.preimage measurable_fst).inter (measurableSet_relation F t hF)
  have hi (z : N) : InjOn proj (D z) := fun _ hw _ hv => (hb z hw.1).injOn hw.2 hv.2
  obtain ⟨L, hl, hleft⟩ := measurable_fiber_inverse hd hpr.measurable hi id
  refine ⟨Cᶜ, L, hm.compl, ae_iff.mpr (by simpa using hn), hl, fun z hz =>
    ⟨hb z hz, fun y hy => ?_⟩⟩
  obtain ⟨w, hw, rfl⟩ := (hb z hz).surjOn hy
  rw [hleft z w ⟨hz, hw⟩]
  exact ⟨hw, rfl⟩

omit [IsProbabilityMeasure μ] in
/-- Equality of labels means equality downstairs and membership in
the same lifted fast leaf, on one full set of pairs of centers. -/
theorem exists_fast_refinement (hp : MeasurePreserving proj ν μ)
    (hl : Continuous proj) (hF : Continuous F.symm) (hpres : MeasurePreserving F ν ν)
    (hfac : Function.Semiconj proj F f)
    (hbij : ∀ᵐ z ∂ν, BijOn proj (FastLeaf F t z) (FastLeaf f t (proj z)))
    (ha : Measurable a) (hsub : ∀ᵐ x ∂μ, ∀ y, a y = a x → y ∈ FastLeaf f t x)
    (hinc : mY.comap a ≤ (mY.comap a).comap f) :
    ∃ (D : Type) (_ : MeasurableSpace D) (_ : StandardBorelSpace D) (d : N → D),
      FastRefinement ν F F t id (a ∘ proj) d := by
  obtain ⟨V, L, _, hV, hL, hlift⟩ := measurable_leaf_inverse hl hF hbij
  let c := a ∘ proj
  have hc := ha.comp hp.measurable
  let κ := (condExpKernel ν (mY.comap c)).comap id (measurable_id'' hc.comap_le)
  let T (z w : N) := L z (proj w)
  have hT : Measurable (Function.uncurry T) :=
    hL.comp (measurable_fst.prodMk (hp.measurable.comp measurable_snd))
  let U := {z : N | z ∈ V ∧ (∀ y, a y = a (proj z) → y ∈ FastLeaf f t (proj z)) ∧
    ∀ᵐ w ∂κ z, c w = c z}
  have hU : ∀ᵐ z ∂ν, z ∈ U :=
    hV.and ((hp.quasiMeasurePreserving.ae hsub).and (ae_same_label hc))
  obtain ⟨E, mE, hE, e, he, hcode⟩ := exists_pushforward_code κ hT
  have hmass (z : N) (hz : z ∈ U) : ∀ᵐ v ∂(κ z).map (T z), v ∈ FastLeaf F t z := by
    have hm : MeasurableSet (FastLeaf F t z) := by
      rw [fastLeaf_eq]
      exact measurable_prodMk_left (measurableSet_relation F t hF)
    have h : Measurable (T z) := hT.of_uncurry_left
    apply (ae_map_iff h.aemeasurable hm).mpr
    exact hz.2.2.mono fun w hw => ((hlift z hz.1).2 (proj w) (hz.2.1 _ hw)).1
  have hpair (z : N) (hz : z ∈ U) (w : N) (hw : w ∈ U) :
      (c w, e w) = (c z, e z) ↔ c w = c z ∧ w ∈ FastLeaf F t z := by
    rw [Prod.mk.injEq, hcode]
    refine and_congr_right fun h => ?_
    constructor
    · intro hlaw
      have hmw := hmass w hw
      rw [hlaw] at hmw
      have hm : Measurable (T z) := hT.of_uncurry_left
      have : IsProbabilityMeasure ((κ z).map (T z)) :=
        (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
      obtain ⟨v, hv, hv'⟩ := ((hmass z hz).and hmw).exists
      rw [fastLeaf_eq] at hv hv' ⊢
      exact mem_trans hv (mem_symm hv')
    · intro hwz
      have hs : FastLeaf F t w = FastLeaf F t z := by
        rw [fastLeaf_eq] at hwz
        rw [fastLeaf_eq, fastLeaf_eq, leaf_eq hwz]
      rw [show κ w = κ z from law_eq_of_label_eq (μ := ν) h]
      apply Measure.map_congr
      filter_upwards [hz.2.2] with v hv
      obtain ⟨hu, hpu⟩ := (hlift w hw.1).2 (proj v) (hw.2.1 _ (hv.trans h.symm))
      obtain ⟨hu', hpu'⟩ := (hlift z hz.1).2 (proj v) (hz.2.1 _ hv)
      rw [hs] at hu
      exact (hlift z hz.1).1.injOn hu hu' (hpu.trans hpu'.symm)
  obtain ⟨D, mD, hD, d, Z, hd, hr, hi, hZ, hdesc⟩ :=
    increasing_label_of_backward_relation (R := fun z w => w ∈ FastLeaf F t z)
      hF.measurable hpres hc (hc.prodMk he) hU hpair (factor_increasing hfac hinc)
        (fun z w h => by rwa [fastLeaf_eq, mem_symm_apply_iff, ← fastLeaf_eq])
  exact ⟨D, mD, hD, d, hd, hr, hi, Z, hZ, hdesc⟩

omit [StandardBorelSpace Y] [StandardBorelSpace B] [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [CompactSpace M] [BorelSpace M] [CompactSpace N] [BorelSpace N] in
/-- A tube intersected with the lifted leaf suffices for subordination. -/
theorem FastRefinement.relative_factor {K : ℝ≥0}
    (H : FastRefinement ν F F t id (a ∘ proj) b)
    (hp : MeasurePreserving proj ν μ) (hl : LipschitzWith K proj)
    (hfac : Function.Semiconj proj F f)
    (hinner : ∃ U : Set M, (∀ᵐ x ∂μ, x ∈ U) ∧
      ∀ᵐ x ∂μ, ∃ r : ℝ, 0 < r ∧ Tube f t r x ∩ U ⊆ {y | a y = a x}) :
    RelativeFastLabel ν F t b := by
  obtain ⟨Z, hZ, hz⟩ := H.atoms
  obtain ⟨U, hU, hu⟩ := hinner
  refine ⟨Z ∩ proj ⁻¹' U, hZ.and (hp.quasiMeasurePreserving.ae hU), ?_⟩
  filter_upwards [hZ, hp.quasiMeasurePreserving.ae hu] with z h1 h2
  constructor
  · intro w hw he
    rw [← fastLeaf_eq]
    exact ((hz z h1 w hw.1).mp he).2
  · obtain ⟨s, hs, ha⟩ := h2
    obtain ⟨r, hr, hmap⟩ := exists_tube_mapsTo_of_factor hl hfac z t hs
    refine ⟨r, hr, ?_⟩
    intro w hw hleaf ht
    rw [← fastLeaf_eq] at hleaf
    exact (hz z h1 w hw.1).mpr ⟨ha ⟨hmap ht, hw.2⟩, hleaf⟩

end InvariantGraphs
