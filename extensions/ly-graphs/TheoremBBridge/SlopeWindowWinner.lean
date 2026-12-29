import TheoremBBridge.SlopeWindow

/-!
# A dominant coordinate for a continuous invariant line

With a strict gap, a winning coordinate beats every lower coordinate
at the next step. The largest possible winner therefore has a trapping
cone with nonempty interior. Full support and ergodicity spread its
closed cone over the entire base.
-/

open MeasureTheory Filter Set

namespace LedrappierYoung.StrongArc.Cone

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] {f : X → X}

theorem winner (he : Ergodic f μ) (c : X → Fin 3 → ℝ)
    (hc : ∀ i, Continuous fun x => c x i)
    (h : ∀ x j, (∀ i, c x i ≤ c x j) → ∀ i < j, c (f x) i < c (f x) j) :
    ∃ j, ∀ x i, c x i ≤ c x j := by
  classical
  let K := Finset.univ.filter fun j => ∃ x, ∀ i, c x i ≤ c x j
  have hex (x : X) : ∃ j ∈ K, ∀ i, c x i ≤ c x j := by
    obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (c x) Finset.univ_nonempty
    have ht (i : Fin 3) := hj i (Finset.mem_univ i)
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,ht⟩,ht⟩
  have hk : K.Nonempty := by
    obtain ⟨x,_⟩ := (show ∀ᵐ _x ∂μ, True from .of_forall fun _ => trivial).exists
    obtain ⟨j,hj,_⟩ := hex x
    exact ⟨j,hj⟩
  let j := K.max' hk
  let U := {x | ∀ i, c x i ≤ c x j}
  let O := {x | ∀ i < j, c x i < c x j}
  have hU : IsClosed U := by
    simp only [U,ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (hc i) (hc j)
  have hO : IsOpen O := by
    simp only [O,ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ =>
      isOpen_lt (hc i) (hc j)
  have hOU : O ⊆ U := by
    intro x hx
    obtain ⟨i,hi,hi'⟩ := hex x
    rcases lt_or_eq_of_le (show i ≤ j from K.le_max' i hi) with hij | rfl
    · exact ((hx i hij).not_ge (hi' j)).elim
    exact hi'
  obtain ⟨x,hx⟩ := (Finset.mem_filter.mp (K.max'_mem hk)).2
  have hne : O.Nonempty := ⟨f x,h x j hx⟩
  have hi : U ⊆ f ⁻¹' U := fun x hx => hOU (h x j hx)
  have hall : U = univ := by
    rcases he.ae_empty_or_univ_of_ae_le_preimage' hU.measurableSet.nullMeasurableSet
      hi.eventuallySubset (measure_ne_top _ _) with ha | ha
    · exact ((hO.measure_pos μ hne).ne' (measure_mono_null hOU (ae_eq_empty.mp ha))).elim
    exact hU.ae_eq_univ_iff_eq.mp ha
  exact ⟨j,fun x => (show x ∈ U by rw [hall]; trivial)⟩

end LedrappierYoung.StrongArc.Cone
