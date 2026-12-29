import PesinBridge.WindowTracking
import PesinBridge.TubeCode

/-!
# Countable codes for a relation closed on pairs of compact blocks

The blocks may overlap and need not form a partition. A coordinate records
whether a section meets a fixed compact block inside the closure of a
basic open set. Only the input point ranges over a countable union.
-/

open Set MeasureTheory Topology TopologicalSpace

namespace InvariantGraphs

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]

theorem compact_section_codes {R : X → X → Prop} {K : ℕ → Set X}
    (h : ∀ i j, IsClosed {p : X × X | p.1 ∈ K i ∧ p.2 ∈ K j ∧ R p.1 p.2}) :
    ∃ g : X → ℕ → ℕ → Bool, Measurable g ∧
      ∀ x ∈ ⋃ i, K i, ∀ y ∈ ⋃ i, K i,
        g x = g y ↔ ∀ z ∈ ⋃ j, K j, (R x z ↔ R y z) := by
  classical
  obtain ⟨B,hB⟩ := exists_seq_basis X
  let H (j n : ℕ) := {x | ∃ z ∈ K j, z ∈ closure (B n) ∧ R x z}
  let U := ⋃ i, K i
  have hm (j n : ℕ) : MeasurableSet (U ∩ H j n) := by
    have he : U ∩ H j n = ⋃ i, Prod.fst '' ({p : X × X |
        p.1 ∈ K i ∧ p.2 ∈ K j ∧ R p.1 p.2} ∩ Prod.snd ⁻¹' closure (B n)) := by
      ext x
      constructor
      · rintro ⟨hx,z,hz,hz',hr⟩
        obtain ⟨i,hi⟩ := mem_iUnion.mp hx
        exact mem_iUnion.mpr ⟨i,(x,z),⟨⟨hi,hz,hr⟩,hz'⟩,rfl⟩
      · intro h'
        obtain ⟨i,⟨x,z⟩,⟨⟨hi,hz,hr⟩,hz'⟩,rfl⟩ := mem_iUnion.mp h'
        exact ⟨mem_iUnion.mpr ⟨i,hi⟩,z,hz,hz',hr⟩
    rw [he]
    exact .iUnion fun i => (isClosedMap_fst_of_compactSpace _
      ((h i j).inter (isClosed_closure.preimage continuous_snd))).measurableSet
  have sub {x y : X} (hy : y ∈ U)
      (he : ∀ j n, x ∈ H j n → y ∈ H j n) {z : X} (hz : z ∈ U)
      (hr : R x z) : R y z := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp hy
    obtain ⟨j,hj⟩ := mem_iUnion.mp hz
    by_contra hn
    have hc : IsClosed {w | y ∈ K i ∧ w ∈ K j ∧ R y w} :=
      (h i j).preimage (continuous_const.prodMk continuous_id)
    obtain ⟨_,⟨n,rfl⟩,hv,hs⟩ := hB.exists_closure_subset
      (hc.isOpen_compl.mem_nhds (show z ∈ _ from fun e => hn e.2.2))
    obtain ⟨w,hw,hw',hr'⟩ := he j n ⟨z,hj,subset_closure hv,hr⟩
    exact hs hw' ⟨hi,hw,hr'⟩
  refine ⟨fun x j n => decide (x ∈ U ∩ H j n), measurable_pi_iff.mpr fun j =>
    measurable_pi_iff.mpr fun n => ?_, ?_⟩
  · apply measurable_to_bool
    simpa only [preimage,mem_singleton_iff,Bool.decide_iff,ofPred_mem_eq] using hm j n
  intro x hx y hy
  constructor
  · intro hg z hz
    have he (j n : ℕ) : x ∈ H j n ↔ y ∈ H j n := by
      have h' : x ∈ U ∩ H j n ↔ y ∈ U ∩ H j n :=
        decide_eq_decide.mp (congrFun (congrFun hg j) n)
      exact ⟨fun e => (h'.mp ⟨hx,e⟩).2,fun e => (h'.mpr ⟨hy,e⟩).2⟩
    exact ⟨sub hy (fun j n => (he j n).mp) hz,sub hx (fun j n => (he j n).mpr) hz⟩
  · intro he
    funext j n
    apply decide_eq_decide.mpr
    constructor
    · rintro ⟨_,z,hz,hz',hr⟩
      exact ⟨hy,z,hz,hz',(he z (mem_iUnion.mpr ⟨j,hz⟩)).mp hr⟩
    · rintro ⟨_,z,hz,hz',hr⟩
      exact ⟨hx,z,hz,hz',(he z (mem_iUnion.mpr ⟨j,hz⟩)).mpr hr⟩

theorem fast_section_codes {Z : Type} [MetricSpace Z] {φ : X → Z}
    {a : X → ℕ → Bool} {τ : ℝ} {F : Z ≃ Z} {K : ℕ → Set X}
    (h : ∀ i j, IsClosed {p : X × X | p.1 ∈ K i ∧ p.2 ∈ K j ∧
      a p.1 = a p.2 ∧ φ p.2 ∈ FastLeaf F τ (φ p.1)}) :
    ∃ g : X → ℕ → ℕ → Bool, Measurable g ∧
      ∀ x ∈ ⋃ i, K i, ∀ y ∈ ⋃ i, K i, a x = a y →
        (g x = g y ↔ φ y ∈ FastLeaf F τ (φ x)) := by
  obtain ⟨g,hg,he⟩ := compact_section_codes
    (R := fun x y => a x = a y ∧ φ y ∈ FastLeaf F τ (φ x)) h
  refine ⟨g,hg,fun x hx y hy ha => ?_⟩
  rw [he x hx y hy]
  constructor
  · intro h'
    exact ((h' y hy).mpr ⟨rfl,by rw [fastLeaf_eq]; exact SmoothDynamics.FastLeaves.mem_self _ _ _⟩).2
  · intro h' z _
    rw [fastLeaf_eq] at h'
    rw [fastLeaf_eq,fastLeaf_eq,SmoothDynamics.FastLeaves.leaf_eq h',ha]

end InvariantGraphs
