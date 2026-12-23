import PesinBridge.CrossPositive
import PesinBridge.ChangeRate
import PesinBridge.LossDichotomy

/-!
# Intrinsic partial entropy at a fixed fast cut

Any two increasing subordinate labels give the same one-step entropy.
Subordination is required only on a conull set. The result uses neither
an ambient absolute continuity assumption nor a finite entropy assumption
on the second label.
-/

open Filter MeasureTheory MeasurableSpace Set

namespace InvariantGraphs

variable {X Y B : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [mY : MeasurableSpace Y] [StandardBorelSpace Y]
    [mB : MeasurableSpace B] [StandardBorelSpace B]
    {μ : Measure X} [IsProbabilityMeasure μ] {a : X → Y} {b : X → B}
    {f : X ≃ X} {t r s : ℝ}

/-- The class of labels used to compute partial entropy. -/
structure IncreasingSubordinate (μ : Measure X) (f : X ≃ X) (t : ℝ) (a : X → Y) : Prop where
  meas : Measurable a
  increasing : mY.comap a ≤ (mY.comap a).comap f
  sub : SubordinateMod μ f t a

theorem BasePartition.subordinate (h : BasePartition μ f t a) :
    IncreasingSubordinate μ f t a := by
  refine ⟨h.meas, h.increasing, univ, MeasurableSet.univ, ae_of_all _ mem_univ, ?_⟩
  filter_upwards [h.leaf, h.inner] with x hx hy
  exact ⟨fun y _ => hx y, by simpa using hy⟩

theorem IncreasingSubordinate.same_rate (ha : IncreasingSubordinate μ f t a)
    (hb : IncreasingSubordinate μ f t b) (hf : MeasurePreserving f μ μ)
    (hi : Continuous f.symm) (ht : 0 < t) (hfin : FiniteStep μ f a) :
    FiniteStep μ f b ∧ stepRate μ f b = stepRate μ f a :=
  stepRate_of_overlap hf ha.meas hb.meas ha.increasing hb.increasing
    (ha.sub.cross_positive hb.sub hi ht ha.meas hb.meas)
    (hb.sub.cross_positive ha.sub hi ht hb.meas ha.meas) hfin

/-- A nonvacuous characterization of the partial entropy by the Shannon
supremum for every increasing subordinate label at the specified cut. -/
structure HasFastEntropy (μ : Measure X) [IsProbabilityMeasure μ] (f : X ≃ X)
    (t r : ℝ) : Prop where
  exists_label : ∃ (Y : Type) (_ : MeasurableSpace Y) (_ : StandardBorelSpace Y)
      (a : X → Y), IncreasingSubordinate μ f t a
  all_labels : ∀ {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y] {a : X → Y},
      IncreasingSubordinate μ f t a → IsLUB (finiteRates μ f a) r

theorem HasFastEntropy.unique (hr : HasFastEntropy μ f t r)
    (hs : HasFastEntropy μ f t s) : r = s := by
  obtain ⟨_, _, _, _, h⟩ := hr.exists_label
  exact (hr.all_labels h).unique (hs.all_labels h)

theorem IncreasingSubordinate.entropy (ha : IncreasingSubordinate μ f t a)
    (hf : MeasurePreserving f μ μ) (hi : Continuous f.symm) (ht : 0 < t)
    (hfin : FiniteStep μ f a) : HasFastEntropy μ f t (stepRate μ f a) := by
  refine ⟨⟨Y, mY, inferInstance, a, ha⟩, ?_⟩
  intro B mB hB b hb
  obtain ⟨hbi, he⟩ := ha.same_rate hb hf hi ht hfin
  rw [← he]
  exact hbi.isLUB hf.measurable hb.meas

variable {N : Type} [MetricSpace N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N]
    {ν : Measure N} [IsProbabilityMeasure ν] {F : N ≃ N} {proj : N → X} {φ : X → N}
    {c : N → B}

/-- Both terms in the loss are independent of the labels. -/
theorem LossDichotomy.intrinsic (h : LossDichotomy μ ν f F proj φ t a c)
    (p : BasePartition μ f t a) (hf : MeasurePreserving f μ μ) (hF : MeasurePreserving F ν ν)
    (hi : Continuous f.symm) (hI : Continuous F.symm) (ht : 0 < t) :
    HasFastEntropy μ f t (stepRate μ f a) ∧ HasFastEntropy ν F t (stepRate ν F c) := by
  have hc : IncreasingSubordinate ν F t c :=
    ⟨h.comparison.measured, h.comparison.increasing, h.subordinate⟩
  exact ⟨p.subordinate.entropy hf hi ht h.comparison.baseFinite,
    hc.entropy hF hI ht h.comparison.graphFinite⟩

end InvariantGraphs
