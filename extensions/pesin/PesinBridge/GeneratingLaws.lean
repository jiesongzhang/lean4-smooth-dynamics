module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Determination of a probability by increasing labels

When the labels generate nested sigma algebras, their individual laws
determine the law of the whole name. Injectivity of the name on a common
conull Borel set then identifies the two underlying probabilities.
-/

@[expose] public section

open MeasureTheory MeasurableSpace Set

namespace InvariantGraphs

variable {M Y : Type*} [mM : MeasurableSpace M] [StandardBorelSpace M]
    [mY : MeasurableSpace Y] [StandardBorelSpace Y] {Z : Set M}

/-- A sequence of increasingly informative observations determines the
measure if their joint name separates points on a common conull set. -/
theorem eq_of_nested_maps (ρ σ : Measure M) [IsProbabilityMeasure ρ]
    [IsProbabilityMeasure σ] {b : ℕ → M → Y} (hb : ∀ n, Measurable (b n))
    (hmono : Monotone fun n => mY.comap (b n))
    (hZ : MeasurableSet Z) (hgen : InjOn (fun x n => b n x) Z)
    (hρ : ∀ᵐ x ∂ρ, x ∈ Z) (hσ : ∀ᵐ x ∂σ, x ∈ Z)
    (heq : ∀ n, ρ.map (b n) = σ.map (b n)) : ρ = σ := by
  let C (x : M) (n : ℕ) := b n x
  let D (n : ℕ) := {s : Set M | MeasurableSet[mY.comap (b n)] s}
  have hC : Measurable C := measurable_pi_iff.mpr hb
  have hpi : IsPiSystem (⋃ n, D n) := by
    refine isPiSystem_iUnion_of_monotone D (fun n => @isPiSystem_measurableSet M
      (mY.comap (b n))) ?_
    exact fun _ _ h _ hs => hmono h _ hs
  have hspace : (MeasurableSpace.pi.comap C) = generateFrom (⋃ n, D n) := by
    rw [← iSup_generateFrom]
    refine (MeasurableSpace.comap_process_pi b).trans ?_
    exact iSup_congr fun n => (@generateFrom_measurableSet M (mY.comap (b n))).symm
  have hbasic : ∀ s ∈ ⋃ n, D n, ρ s = σ s := by
    intro s hs
    obtain ⟨n, hn⟩ := mem_iUnion.mp hs
    obtain ⟨u, hu, rfl⟩ := measurableSet_comap.mp hn
    rw [← Measure.map_apply (hb n) hu, heq n, Measure.map_apply (hb n) hu]
  refine Measure.ext fun s hs => ?_
  let B := C '' (s ∩ Z)
  have hB : MeasurableSet B :=
    (hs.inter hZ).image_of_measurable_injOn hC (hgen.mono inter_subset_right)
  have he : ρ (C ⁻¹' B) = σ (C ⁻¹' B) :=
    ext_on_measurableSpace_of_generate_finite mM _ hbasic hC.comap_le hspace hpi
      (by simp) (measurableSet_comap.mpr ⟨B, hB, rfl⟩)
  have hx (x : M) (hz : x ∈ Z) : x ∈ s ↔ x ∈ C ⁻¹' B := by
    refine ⟨fun h => ⟨x, ⟨h, hz⟩, rfl⟩, ?_⟩
    rintro ⟨y, ⟨hy, hyz⟩, h⟩
    exact hgen hyz hz h ▸ hy
  exact (measure_congr (hρ.mono hx)).trans (he.trans (measure_congr (hσ.mono hx)).symm)

/-- For an increasing generating partition it suffices to compare the
distributions of the single label at every nonnegative time. -/
theorem eq_of_generating_maps {f : M ≃ M} {a : M → Y} (ρ σ : Measure M)
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure σ]
    (hf : Measurable f) (ha : Measurable a)
    (hinc : mY.comap a ≤ (mY.comap a).comap f)
    (hZ : MeasurableSet Z)
    (hgen : Set.InjOn (fun x (n : ℕ) => a (f^[n] x)) Z)
    (hρ : ∀ᵐ x ∂ρ, x ∈ Z) (hσ : ∀ᵐ x ∂σ, x ∈ Z)
    (heq : ∀ n : ℕ, ρ.map (a ∘ f^[n]) = σ.map (a ∘ f^[n])) : ρ = σ := by
  refine eq_of_nested_maps ρ σ (b := fun n => a ∘ f^[n]) (fun n => ha.comp (hf.iterate n))
    (monotone_nat_of_le_succ ?_) hZ hgen hρ hσ heq
  intro n
  simp only [Function.iterate_succ', ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hinc

end InvariantGraphs
