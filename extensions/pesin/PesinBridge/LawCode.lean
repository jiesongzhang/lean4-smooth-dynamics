import PesinBridge.Entire
import PesinBridge.KernelCode

/-!
# Measurable labels from conditional laws of leafwise lifts

A single conditional probability on a base atom can be lifted using each
of its centers. Two lifts have the same law exactly when the two centers
upstairs belong to the same fast leaf. A countable generating algebra
encodes these laws without choosing a representative in each atom.
-/

open Filter MeasureTheory MeasurableSpace ProbabilityTheory Set
open scoped ENNReal

namespace InvariantGraphs

/-- On each base atom, distinguish the lifted fast leaves by their laws.
Only the distinguished centers need bijectivity and the lift property.
No regularity of other points in the atom is assumed. -/
theorem exists_law_code {M N : Type} [MetricSpace M] [MetricSpace N]
    [CompactSpace M] [CompactSpace N] [MeasurableSpace M] [BorelSpace M]
    [MeasurableSpace N] [BorelSpace N] {Y : Type} [MeasurableSpace Y]
    [StandardBorelSpace Y] {a : M → Y} {Z : Set M} {f : M ≃ M} {F : N ≃ N}
    {proj : N → M} {φ : M → N} {t : ℝ} (ha : Measurable a)
    (κ : Kernel M M) [IsMarkovKernel κ]
    (hκ : ∀ x ∈ Z, ∀ y ∈ Z, a y = a x → κ y = κ x)
    (hfull : ∀ x ∈ Z, ∀ᵐ y ∂κ x, a y = a x)
    (hF : Continuous F.symm)
    (hbij : ∀ x ∈ Z, Set.BijOn proj (FastLeaf F t (φ x)) (FastLeaf f t x))
    (hsub : ∀ x ∈ Z, ∀ y, a y = a x → y ∈ FastLeaf f t x)
    {L : M → M → N} (hL : Measurable (Function.uncurry L))
    (hlift : ∀ x ∈ Z, ∀ y ∈ FastLeaf f t x,
      L x y ∈ FastLeaf F t (φ x) ∧ proj (L x y) = y) :
    ∃ (B : Type) (_ : MeasurableSpace B) (_ : StandardBorelSpace B) (b : M → B),
      Measurable b ∧ ∀ x ∈ Z, ∀ y ∈ Z,
        b y = b x ↔ a y = a x ∧ φ y ∈ FastLeaf F t (φ x) := by
  obtain ⟨B, mB, hB, b, hb, hcode⟩ := exists_pushforward_code κ hL
  refine ⟨Y × B, inferInstance, inferInstance, fun x => (a x, b x), ha.prodMk hb, ?_⟩
  have hmass (x : M) (hx : x ∈ Z) : ∀ᵐ z ∂(κ x).map (L x), z ∈ FastLeaf F t (φ x) := by
    have hm : MeasurableSet (FastLeaf F t (φ x)) := by
      rw [fastLeaf_eq]
      exact measurable_prodMk_left (SmoothDynamics.FastLeaves.measurableSet_relation F t hF)
    have h : Measurable (L x) := hL.of_uncurry_left
    apply (ae_map_iff h.aemeasurable hm).mpr
    exact (hfull x hx).mono fun y hy => (hlift x hx y (hsub x hx y hy)).1
  intro x hx y hy
  rw [Prod.mk.injEq, hcode]
  refine and_congr_right fun he => ?_
  constructor
  · intro hl
    have hm := hmass y hy
    rw [hl] at hm
    have hmL : Measurable (L x) := hL.of_uncurry_left
    have : IsProbabilityMeasure ((κ x).map (L x)) :=
      (Measure.isProbabilityMeasure_map_iff hmL.aemeasurable).mpr inferInstance
    obtain ⟨z, hz, hz'⟩ := ((hmass x hx).and hm).exists
    rw [fastLeaf_eq] at hz hz' ⊢
    exact SmoothDynamics.FastLeaves.mem_trans hz (SmoothDynamics.FastLeaves.mem_symm hz')
  · intro hφ
    have hs : FastLeaf F t (φ y) = FastLeaf F t (φ x) := by
      rw [fastLeaf_eq] at hφ
      rw [fastLeaf_eq, fastLeaf_eq, SmoothDynamics.FastLeaves.leaf_eq hφ]
    rw [hκ x hx y hy he]
    apply Measure.map_congr
    filter_upwards [hfull x hx] with z hz
    obtain ⟨hu, hpu⟩ := hlift y hy z (hsub y hy z (hz.trans he.symm))
    obtain ⟨hv, hpv⟩ := hlift x hx z (hsub x hx z hz)
    rw [hs] at hu
    exact (hbij x hx).injOn hu hv (hpu.trans hpv.symm)

end InvariantGraphs
