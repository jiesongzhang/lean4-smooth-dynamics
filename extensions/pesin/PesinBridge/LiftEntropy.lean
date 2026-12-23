import PesinBridge.EntropyRigidity
import PesinBridge.LiftLabel

/-!
# Conditional invariance for the graph measure

Identify the graph with the base by its equivariant section. A label b
is the lifted partition in these coordinates when it refines a by
membership in the same fast leaf upstairs. All laws below are measures
on the base, so the lifted conditional has already been projected.
-/

open Filter MeasureTheory MeasurableSpace Set
open SmoothDynamics.ConditionalCylinder SmoothDynamics.ConditionalPlaques
open SmoothDynamics.ConditionalTower SmoothDynamics.FastLeaves

namespace InvariantGraphs

variable {M N Y B : Type} [MeasurableSpace M] [StandardBorelSpace M]
    [MetricSpace N] [mY : MeasurableSpace Y] [StandardBorelSpace Y]
    [mB : MeasurableSpace B] [StandardBorelSpace B]
    {μ : Measure M} [IsProbabilityMeasure μ] {a : M → Y} {b : M → B}
    {f : M ≃ M} {F : N ≃ N} {t : ℝ} {φ : M → N}

/-- The lift is encoded only on a common conull set. -/
structure FastRefinement (μ : Measure M) (f : M ≃ M) (F : N ≃ N) (t : ℝ)
    (φ : M → N) (a : M → Y) (b : M → B) : Prop where
  meas : Measurable b
  refines : mY.comap a ≤ mB.comap b
  increasing : mB.comap b ≤ (mB.comap b).comap f
  atoms : ∃ Z : Set M, (∀ᵐ x ∂μ, x ∈ Z) ∧
    ∀ x ∈ Z, ∀ y ∈ Z, b y = b x ↔ a y = a x ∧ φ y ∈ FastLeaf F t (φ x)

omit [StandardBorelSpace Y] in
/-- Inside a fine atom, only the future base label has to be revealed. -/
theorem FastRefinement.cylinders (h : FastRefinement μ f F t φ a b)
    (hf : MeasurePreserving f μ μ) (hφ : Function.Semiconj φ f F) :
    ∀ᵐ x ∂μ, ∀ n : ℕ, atom f b x n =ᵐ[law μ b x] atom f a x n := by
  obtain ⟨Z, hz, hZ⟩ := h.atoms
  have hall : ∀ᵐ x ∂μ, ∀ n : ℕ, f^[n] x ∈ Z :=
    ae_all_iff.mpr fun n => (hf.iterate n).quasiMeasurePreserving.ae hz
  filter_upwards [hall, ae_same_label (μ := μ) h.meas,
    ae_ae_condExpKernel h.meas.comap_le hall] with x hx hs hy n
  filter_upwards [hs, hy] with y he hy'
  have hv : ∀ i : ℕ, φ (f^[i] y) ∈ FastLeaf F t (φ (f^[i] x)) := by
    intro i
    induction i with
    | zero => exact ((hZ x (hx 0) y (hy' 0)).mp he).2
    | succ i ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hφ, hφ,
        fastLeaf_eq, mem_apply_iff, ← fastLeaf_eq]
      exact ih
  exact (hZ _ (hx n) _ (hy' n)).trans (and_iff_left (hv n))

/-- The conditional measures agree precisely when the original section
already selects fast lifts for conditional-almost every base point. -/
theorem FastRefinement.laws_iff (h : FastRefinement μ f F t φ a b) (ha : Measurable a) :
    (∀ᵐ x ∂μ, law μ b x = law μ a x) ↔
      ∀ᵐ x ∂μ, ∀ᵐ y ∂law μ a x, φ y ∈ FastLeaf F t (φ x) := by
  obtain ⟨Z, hz, hZ⟩ := h.atoms
  constructor
  · intro he
    filter_upwards [he, hz, ae_same_label (μ := μ) h.meas,
      ae_ae_condExpKernel h.meas.comap_le hz] with x hx hxZ hs hy
    rw [← hx]
    filter_upwards [hs, hy] with y he hyZ using ((hZ x hxZ y hyZ).mp he).2
  · intro he
    filter_upwards [he, hz, ae_same_label (μ := μ) ha, ae_ae_condExpKernel ha.comap_le hz,
      ae_inter_fiber (μ := μ) h.meas h.refines] with x hx hxZ hs hy hi
    have hu : {y | b y = b x} =ᵐ[law μ a x] univ := by
      filter_upwards [hs, hy, hx] with y he hyZ hv
      exact iff_of_true ((hZ x hxZ y hyZ).mpr ⟨he, hv⟩) (mem_univ _)
    ext s hmeas
    have heq : s ∩ {y | b y = b x} =ᵐ[law μ a x] s :=
      hu.mono fun _ hy' => and_iff_left (hy'.mpr (mem_univ _))
    have ht := hi s hmeas
    rw [measure_congr heq, measure_congr hu, measure_univ, one_mul] at ht
    exact ht.symm

/-- The projected conditional invariance theorem, with entropy expressed
by the actual one-step information of these two increasing partitions. -/
theorem FastRefinement.conditional_invariance (h : FastRefinement μ f F t φ a b)
    (hf : MeasurePreserving f μ μ) (hφ : Function.Semiconj φ f F)
    (ha : Measurable a) (hia : mY.comap a ≤ (mY.comap a).comap f)
    (hgen : NameGenerates μ f a) (hfin : FiniteStep μ f a) :
    FiniteStep μ f b ∧ stepRate μ f b ≤ stepRate μ f a ∧
    (stepRate μ f b = stepRate μ f a ↔ ∀ᵐ x ∂μ, law μ b x = law μ a x) ∧
    (stepRate μ f b = stepRate μ f a ↔
      ∀ᵐ x ∂μ, ∀ᵐ y ∂law μ a x, φ y ∈ FastLeaf F t (φ x)) := by
  obtain ⟨hpos, hle, hiff⟩ := entropy_rigidity hf ha h.meas hia h.increasing
    h.refines hgen hfin (h.cylinders hf hφ)
  exact ⟨hpos, hle, hiff, hiff.trans (h.laws_iff ha)⟩

end InvariantGraphs
