import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

/-!
# A comparison for two measures on the same family of atoms

Only the labels met by the exceptional set need to be counted. Each
has positive reference mass, so this list is countable even when the
original label space is uncountable. The union of these full atoms
fits into every test set based at an exceptional point. This gives
a common lower bound for the reference masses of all these tests.
-/

open MeasureTheory Set
open scoped ENNReal

namespace LedrappierYoung.CatModel

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableEq Y]
  {σ τ : Measure X} [IsFiniteMeasure σ] [IsFiniteMeasure τ]
  {D : Set X} {p : X → Y} {T : X → Set X} {c : ℝ}

/-- Bound the exceptional mass without choosing a smallest test set
and without assuming that the sampling measure charges its own atoms. -/
theorem ratio_mass_le (hc : 0 < c) (hp : Measurable p)
    (hsub : ∀ x ∈ D, ∀ y ∈ D, ∀ z, p z = p y → z ∈ T x)
    (hbad : ∀ x ∈ D, τ.real (T x) * σ.real {z | p z = p x} <
      c * τ.real {z | p z = p x}) :
    σ.real D ≤ c := by
  rcases D.eq_empty_or_nonempty with rfl | ⟨x₀,hx₀⟩
  · rw [measureReal_empty]
    exact hc.le
  have hpos (x : X) (hx : x ∈ D) : 0 < τ.real {z | p z = p x} := by
    apply pos_of_mul_pos_right _ hc.le
    exact (mul_nonneg measureReal_nonneg measureReal_nonneg).trans_lt (hbad x hx)
  have hcnt : (p '' D).Countable := by
    apply (Measure.countable_meas_level_set_pos (μ := τ) hp).mono
    rintro _ ⟨x,hx,rfl⟩
    exact (ENNReal.toReal_pos_iff.mp (hpos x hx)).1
  let := hcnt.to_subtype
  let F := fun i : p '' D => {z | p z = i.1}
  have hm : ∀ i, MeasurableSet (F i) := fun _ => measurableSet_eq_fun hp measurable_const
  have hd : Pairwise (Function.onFun Disjoint F) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun _ hi hj => hij (Subtype.ext (hi.symm.trans hj))
  let U := ⋃ i, F i
  have hF (x : X) (hx : x ∈ D) : {z | p z = p x} ⊆ U :=
    subset_iUnion F ⟨p x,mem_image_of_mem p hx⟩
  have hDU : D ⊆ U := fun x hx => hF x hx rfl
  have hUT (x : X) (hx : x ∈ D) : U ⊆ T x := by
    intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    obtain ⟨y,hy,he⟩ := i.2
    exact hsub x hx y hy z (hi.trans he.symm)
  have hU : 0 < τ.real U := (hpos x₀ hx₀).trans_le (measureReal_mono (hF x₀ hx₀))
  have hbound (i : p '' D) : τ.real U * σ.real (F i) ≤ c * τ.real (F i) := by
    obtain ⟨y,hy,he⟩ := i.2
    have hf : F i = {z | p z = p y} := by rw [he]
    rw [hf]
    exact (mul_le_mul_of_nonneg_right (measureReal_mono (hUT y hy))
      measureReal_nonneg).trans (hbad y hy).le
  refine (measureReal_mono hDU).trans (le_of_mul_le_mul_left ?_ hU)
  rw [mul_comm (τ.real U) c]
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc.le hU.le)).mp
  rw [ENNReal.ofReal_mul hU.le, ENNReal.ofReal_mul hc.le, ofReal_measureReal, ofReal_measureReal]
  change τ U * σ (⋃ i, F i) ≤ ENNReal.ofReal c * τ (⋃ i, F i)
  conv_lhs => rw [measure_iUnion (μ := σ) hd hm,← ENNReal.tsum_mul_left]
  conv_rhs => rw [measure_iUnion (μ := τ) hd hm,← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun i => ?_
  have hi := ENNReal.ofReal_le_ofReal (hbound i)
  rwa [ENNReal.ofReal_mul hU.le,ENNReal.ofReal_mul hc.le,ofReal_measureReal,
    ofReal_measureReal,ofReal_measureReal] at hi

end LedrappierYoung.CatModel
