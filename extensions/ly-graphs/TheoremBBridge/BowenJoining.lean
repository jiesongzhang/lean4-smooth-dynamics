import TheoremBBridge.BowenCoordinates

/-!
# Hausdorff dimension of finite joinings with different directional rates

For an arbitrary ergodic joining of the coordinate systems, the
dimension of each subjoining is the weighted sum of the KS entropy
increments of its slow subfamilies. Positive and negative rates can
induce different filtrations, and coordinates may have the same rates.
The formula also applies to any measured image whose metric is
comparable to that of the subfamily on a conull set.
-/

open MeasureTheory Filter Set Metric ErgodicTheory.Entropy
open SmoothDynamics.GrowthTransport SmoothDynamics.Subordinate
open LedrappierYoung
open scoped Classical

namespace InvariantGraphs.Bowen

open PartitionBridge

noncomputable section

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {T : X ≃ X}

/-- Pulling back a finite observation along a factor preserves its
process entropy. This follows directly from equality of word masses. -/
theorem entropy_pull [StandardBorelSpace X] [IsProbabilityMeasure μ]
    {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z]
    {ν : Measure Z} [IsProbabilityMeasure ν] {g : Z ≃ Z} {φ : X → Z}
    {I : Type} [Fintype I] [MeasurableSpace I] [StandardBorelSpace I] {p : Z → I}
    (ht : Ergodic T μ) (hφ : MeasurePreserving φ μ ν)
    (hg : Measurable g) (h : Function.Semiconj φ T g) (hp : Measurable p) :
    pastEntropy μ ht.measurable (hp.comp hφ.measurable) = pastEntropy ν hg hp := by
  have hf := hφ.ergodic_of_ergodic_semiconj ht hg h
  have h₁ := centeredWord_rates ht (GeometricBound.inverse_measurable ht.measurable)
    (hp.comp hφ.measurable)
  have h₂ := centeredWord_rates hf (GeometricBound.inverse_measurable hg) hp
  obtain ⟨x, hx, hy⟩ := (h₁.and (hφ.quasiMeasurePreserving.ae h₂)).exists
  have he (n : ℕ) :
      μ.real ((centeredWord ht.measurable (hp.comp hφ.measurable) n).cell x) =
      ν.real ((centeredWord hg hp n).cell (φ x)) := by
    let U := centeredWord hg hp n
    have heq (z : X) : (centeredWord ht.measurable (hp.comp hφ.measurable) n).read z =
        U.read (φ z) := funext fun j => congrArg p (h.iterate_right j.val z)
    have hcell : (centeredWord ht.measurable (hp.comp hφ.measurable) n).cell x =
        φ ⁻¹' U.cell (φ x) := by
      ext y
      change (centeredWord ht.measurable (hp.comp hφ.measurable) n).read y =
        (centeredWord ht.measurable (hp.comp hφ.measurable) n).read x ↔
          U.read (φ y) = U.read (φ x)
      rw [heq, heq]
      rfl
    have hm : MeasurableSet (U.cell (φ x)) := U.meas (measurableSet_singleton _)
    rw [hcell, measureReal_def, hφ.measure_preimage hm.nullMeasurableSet]
    rfl
  apply neg_injective
  have hz := hx.2
  simp_rw [he] at hz
  exact tendsto_nhds_unique hz.2 hy.2.2

namespace Coordinates

variable {ι : Type} {Y : ι → Type} [∀ i, MetricSpace (Y i)] [∀ i, MeasurableSpace (Y i)]
    {a b : ι → ℝ} (C : Coordinates μ T Y a b)

/-- Joint projection to a selected family. -/
def project (s : Finset ι) (x : X) : (i : s) → Y i := fun i => C.π i x

/-- Product of the selected dynamics. -/
def system (s : Finset ι) : ((i : s) → Y i) ≃ ((i : s) → Y i) :=
  Equiv.piCongrRight fun i : s => C.g i

/-- KS entropy of the projected joining, as a real. Its finiteness
will follow from the metric criteria on the separate coordinates. -/
def score (s : Finset ι) : ℝ := (ksEntropy (μ.map (C.project s)) (C.system s)).toReal

/-- The two independently ordered sums of relative entropies. -/
def dimension (s : Finset ι) : ℝ := weighted a C.score s + weighted b C.score s

theorem project_preserving (s : Finset ι) :
    MeasurePreserving (C.project s) μ (μ.map (C.project s)) :=
  ⟨measurable_pi_iff.mpr fun i => (C.proj i).measurable, rfl⟩

theorem system_measurable (s : Finset ι) : Measurable (C.system s) :=
  measurable_pi_iff.mpr fun i => (C.meas i).comp (measurable_pi_apply i)

theorem project_comm (s : Finset ι) : Function.Semiconj (C.project s) T (C.system s) :=
  fun x => funext fun i => C.comm i x

theorem project_ergodic (ht : Ergodic T μ) (s : Finset ι) :
    Ergodic (C.system s) (μ.map (C.project s)) :=
  (C.project_preserving s).ergodic_of_ergodic_semiconj ht (C.system_measurable s)
    (C.project_comm s)

theorem project_measures (s : Finset ι) : C.Measures (C.project s) s := by
  refine ⟨univ, 1, 1, ae_of_all _ mem_univ, zero_lt_one, zero_lt_one, fun x _ y _ => ⟨?_, ?_⟩⟩
  · intro i hi
    rw [one_mul]
    exact dist_le_pi_dist (C.project s x) (C.project s y) ⟨i, hi⟩
  · intro r hr h
    rw [one_mul]
    exact (dist_pi_lt_iff hr).mpr fun i => h i i.prop

/-- A joined observation of coordinate generators generates every
subjoining, including those with singular or diagonal couplings. -/
theorem joint_separates (p : ∀ i, Block (Y i)) (hp : ∀ i, Regular (C.m i) (p i) (C.ε i))
    (s : Finset ι) :
    ∃ D : Set ((i : s) → Y i), MeasurableSet D ∧
      (∀ᵐ z ∂μ.map (C.project s), z ∈ D) ∧
      InjOn (fun z (n : ℕ) => past (C.system s)
        (fun w (i : s) => (p i).read (w i)) ((C.system s)^[n] z)) D := by
  choose E hE hfull hsep using fun i => (C.bound i).separates (hp i)
  let D := ⋂ i : s, (fun z : (j : s) → Y j => z i) ⁻¹' E i
  have hm : MeasurableSet D := MeasurableSet.iInter fun i => measurable_pi_apply i (hE i)
  refine ⟨D, hm, ?_, ?_⟩
  · apply (ae_map_iff (C.project_preserving s).measurable.aemeasurable hm).mpr
    have hs : ∀ᵐ x ∂μ, ∀ i : s, C.π i x ∈ E i :=
      ae_all_iff.mpr fun i => (C.proj i).quasiMeasurePreserving.ae (hfull i)
    exact hs.mono fun _ hx => mem_iInter.mpr hx
  intro x hx y hy he
  funext i
  refine hsep i (mem_iInter.mp hx i) (mem_iInter.mp hy i) ?_
  have hf : Function.Semiconj (fun z : (j : s) → Y j => z i) (C.system s) (C.g i) := fun _ => rfl
  have hb : Function.Semiconj (fun z : (j : s) → Y j => z i)
      (C.system s).symm (C.g i).symm := fun _ => rfl
  funext n k
  change (p i).read ((C.g i).symm^[k] ((C.g i)^[n] (x i))) =
    (p i).read ((C.g i).symm^[k] ((C.g i)^[n] (y i)))
  rw [← hf.iterate_right n x, ← hf.iterate_right n y, ← hb.iterate_right, ← hb.iterate_right]
  exact congrFun (congrFun (congrFun he n) k) i

variable [IsProbabilityMeasure μ]

theorem marginal_probability (i : ι) : IsProbabilityMeasure (C.m i) := by
  rw [← (C.proj i).map_eq]
  exact (Measure.isProbabilityMeasure_map_iff (C.proj i).measurable.aemeasurable).mpr inferInstance

theorem project_probability (s : Finset ι) : IsProbabilityMeasure (μ.map (C.project s)) :=
  (Measure.isProbabilityMeasure_map_iff
    (C.project_preserving s).measurable.aemeasurable).mpr inferInstance

theorem score_symm (ht : Ergodic T μ) : C.symm.score = C.score := by
  funext s
  let := C.project_probability s
  let e : ((i : s) → Y i) ≃ᵐ ((i : s) → Y i) :=
    ⟨C.system s, C.system_measurable s, C.symm.system_measurable s⟩
  exact congrArg EReal.toReal (TwoSided.ksEntropy_symm (T := e)
    (C.project_ergodic ht s).toMeasurePreserving)

variable [Fintype ι] [StandardBorelSpace X] [∀ i, CompactSpace (Y i)] [∀ i, BorelSpace (Y i)]

omit [Fintype ι] [StandardBorelSpace X] in
theorem exists_observers : ∃ p : ∀ i, Block (Y i), ∀ i, Regular (C.m i) (p i) (C.ε i) := by
  have h (i : ι) : ∃ p : Block (Y i), Regular (C.m i) p (C.ε i) := by
    let := C.marginal_probability i
    exact exists_regular _ (C.bound i).scale
  exact Classical.axiomOfChoice h

theorem entropy_eq (ht : Ergodic T μ)
    (p : ∀ i, Block (Y i)) (hp : ∀ i, Regular (C.m i) (p i) (C.ε i)) (s : Finset ι) :
    (Family.entropy μ (C.pull p) ht.measurable s : EReal) =
      ksEntropy (μ.map (C.project s)) (C.system s) := by
  let := C.project_probability s
  let q (w : (i : s) → Y i) (i : s) := (p i).read (w i)
  have hq : Measurable q :=
    measurable_pi_iff.mpr fun i => (p i).meas.comp (measurable_pi_apply i)
  obtain ⟨D, hm, hD, hsep⟩ := C.joint_separates p hp s
  have he := Terminal.terminal_of_injOn (C.project_ergodic ht s).toMeasurePreserving
    (C.symm.system_measurable s) hq hm hD hsep
  rw [← he]
  exact congrArg (fun r : ℝ => (r : EReal)) (entropy_pull ht (C.project_preserving s)
    (C.system_measurable s) (C.project_comm s) hq)

theorem ks_finite (ht : Ergodic T μ) (s : Finset ι) :
    (C.score s : EReal) = ksEntropy (μ.map (C.project s)) (C.system s) := by
  obtain ⟨p, hp⟩ := C.exists_observers
  rw [score, ← C.entropy_eq ht p hp s, EReal.toReal_coe]

theorem entropy_score (ht : Ergodic T μ)
    (p : ∀ i, Block (Y i)) (hp : ∀ i, Regular (C.m i) (p i) (C.ε i)) :
    Family.entropy μ (C.pull p) ht.measurable = C.score := by
  funext s
  rw [score, ← C.entropy_eq ht p hp s, EReal.toReal_coe]

theorem score_mono (ht : Ergodic T μ) : Monotone C.score := by
  obtain ⟨p, hp⟩ := C.exists_observers
  rw [← C.entropy_score ht p hp]
  exact Family.entropy_mono (C.pull p) ht (GeometricBound.inverse_measurable ht.measurable)

/-- Exact dimension expressed entirely in KS entropies. The only
geometric inputs are the coordinate orbit bounds and the metric
comparison on the selected image. -/
theorem exact {Z : Type} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [SecondCountableTopology Z] {ν : Measure Z} [IsProbabilityMeasure ν]
    {φ : X → Z} {s : Finset ι} (ht : Ergodic T μ)
    (hφ : MeasurePreserving φ μ ν) (hm : C.Measures φ s) :
    InvariantGraphs.LedrappierYoung.Exact ν (C.dimension s) := by
  obtain ⟨p, hp⟩ := C.exists_observers
  have hr : Ergodic T.symm μ := Ergodic.symm
    (e := ⟨T, ht.measurable, GeometricBound.inverse_measurable ht.measurable⟩) ht
  have he := C.observer_exact p hp ht hφ hm
  have hb : Family.entropy μ (C.pull p) hr.measurable = C.score :=
    (C.symm.entropy_score hr p hp).trans (C.score_symm ht)
  rw [C.entropy_score ht p hp, hb] at he
  exact he

/-- Every subjoining has exact dimension. No independence or product
structure of its law is required. -/
theorem subjoining_exact (ht : Ergodic T μ) (s : Finset ι) :
    InvariantGraphs.LedrappierYoung.Exact (μ.map (C.project s)) (C.dimension s) := by
  let := C.project_probability s
  exact C.exact ht (C.project_preserving s) (C.project_measures s)

end Coordinates
end
end InvariantGraphs.Bowen
