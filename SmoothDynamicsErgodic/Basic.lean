/-
Copyright (c) 2026 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.ConditionalCylinder
public import SmoothDynamics.GrowthTransport
public import SmoothDynamics.InfoLimit
public import ErgodicTheory.Krieger.SMB.Pointwise
public import ErgodicTheory.Ergodic.Birkhoff

/-!
# Conditional information and the decay of refined atoms

Optional companion to the mathlib-only library. For an increasing partition
given by a standard Borel label, approximate the next label by a canonical
sequence of finite observations. If their conditional entropies have a finite
supremum h, the next atom has positive conditional mass almost everywhere.
In an ergodic system the level-n mass decays at logarithmic rate -h.
-/

@[expose] public section

open MeasureTheory Topology ProbabilityTheory MeasurableSpace Set
open Filter (Tendsto atTop Eventually)
open SmoothDynamics SmoothDynamics.ConditionalCylinder
open ErgodicTheory.Entropy ErgodicTheory.Krieger

namespace SmoothDynamicsErgodic
noncomputable section

variable {X Y : Type} {A : MeasurableSpace X} [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
    [StandardBorelSpace X] [StandardBorelSpace Y] {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X → X} {b : X → Y} {h : ℝ}

/-- Finite approximations to a fibre of the label. -/
private def cylinder (b : X → Y) (n : ℕ) (x : X) : Set X :=
  b ⁻¹' countablePartitionSet n (b x)

omit [StandardBorelSpace X] mX in
private theorem cylinder_anti (b : X → Y) (x : X) :
    Antitone fun n => cylinder b n x := by
  classical
  refine antitone_nat_of_succ_le fun n y hy => ?_
  simp only [cylinder, mem_preimage, countablePartitionSet, memPartitionSet_succ] at hy ⊢
  split_ifs at hy <;> exact hy.1

omit [StandardBorelSpace X] mX in
private theorem cylinder_inter (b : X → Y) (x : X) :
    (⋂ n, cylinder b n x) = {y | b y = b x} := by
  have : @SeparatesPoints Y (generateFrom (⋃ n, countablePartition Y n)) := by
    rw [generateFrom_iUnion_countablePartition]
    infer_instance
  ext y
  simp only [cylinder, mem_iInter, mem_preimage, mem_ofPred_eq]
  constructor
  · intro hy
    apply separating_of_generateFrom (⋃ n, countablePartition Y n)
    intro s hs
    obtain ⟨n, hn⟩ := mem_iUnion.mp hs
    rw [← countablePartitionSet_eq_iff (b x) hn, ← countablePartitionSet_eq_iff (b y) hn,
      countablePartitionSet_of_mem (countablePartitionSet_mem n (b x)) (hy n)]
  · intro hy n
    rw [hy]
    exact mem_countablePartitionSet _ _

private theorem ae_pos_cell (hA : A ≤ mX) {s : Set X} (hs : MeasurableSet s) :
    ∀ᵐ x ∂μ, x ∈ s → 0 < (condExpKernel μ A x).real s := by
  filter_upwards [ConditionalPlaques.ae_pos_on_set (μ := μ) hA hs] with x hx hxs
  exact ENNReal.toReal_pos (hx hxs).ne' (measure_ne_top _ _)

private theorem ae_pos_cylinder (hA : A ≤ mX) (hb : Measurable b) :
    ∀ᵐ x ∂μ, ∀ n, 0 < (condExpKernel μ A x).real (cylinder b n x) ∧
      (condExpKernel μ A x).real (cylinder b n x) ≤ 1 := by
  refine ae_all_iff.mpr fun n => ?_
  have h : ∀ᵐ x ∂μ, ∀ s : countablePartition Y n, b x ∈ s.val →
      0 < (condExpKernel μ A x).real (b ⁻¹' s.val) :=
    ae_all_iff.mpr fun s => ae_pos_cell hA (hb (measurableSet_countablePartition n s.property))
  filter_upwards [h] with x hx
  exact ⟨hx ⟨_, countablePartitionSet_mem n (b x)⟩ (mem_countablePartitionSet _ _),
    measureReal_le_one⟩

private theorem tendsto_cylinder (hb : Measurable b) (x : X) :
    Tendsto (fun n => (condExpKernel μ A x).real (cylinder b n x)) atTop
      (𝓝 ((condExpKernel μ A x).real {y | b y = b x})) := by
  have ht := tendsto_measure_iInter_atTop (μ := condExpKernel μ A x)
    (s := fun n => cylinder b n x)
    (fun n => (hb (measurableSet_countablePartitionSet n (b x))).nullMeasurableSet)
    (cylinder_anti b x) ⟨0, measure_ne_top _ _⟩
  rw [cylinder_inter] at ht
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht

scoped instance (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y] (n : ℕ) :
    Fintype ↥(countablePartition Y n) := (finite_countablePartition Y n).fintype

/-- The finite observation from the first n generator sets of the alphabet. -/
def finiteLabel (μ : Measure X) (hb : Measurable b) (n : ℕ) :
    MeasurePartition μ ↥(countablePartition Y n) where
  cells s := b ⁻¹' s.val
  measurable s := hb (measurableSet_countablePartition n s.property)
  aedisjoint s t h :=
    ((disjoint_countablePartition s.property t.property
      (Subtype.coe_injective.ne h)).preimage b).aedisjoint
  cover := eq_univ_iff_forall.mpr fun x =>
    mem_iUnion.mpr ⟨⟨_, countablePartitionSet_mem n (b x)⟩, mem_countablePartitionSet _ _⟩

omit [StandardBorelSpace X] [IsProbabilityMeasure μ] in
theorem generated_finiteLabel (hb : Measurable b) (n : ℕ) :
    generatedSigmaAlgebra μ (finiteLabel μ hb n) =
      MeasurableSpace.comap b (generateFrom (countablePartition Y n)) := by
  rw [MeasurableSpace.comap_generateFrom, generatedSigmaAlgebra]
  apply congrArg generateFrom
  ext s
  exact ⟨fun ⟨i, hi⟩ => ⟨i.val, i.property, hi⟩, fun ⟨t, ht, he⟩ => ⟨⟨t, ht⟩, he⟩⟩

private theorem information_eq (hb : Measurable b) (n : ℕ) :
    (fun x => -Real.log ((condExpKernel μ A x).real (cylinder b n x))) =
      condInfoFun (𝒜 := A) (finiteLabel μ hb n) := by
  funext x
  let i : ↥(countablePartition Y n) := ⟨_, countablePartitionSet_mem n (b x)⟩
  have hi : x ∈ (finiteLabel μ hb n).cells i := mem_countablePartitionSet _ _
  unfold condInfoFun
  rw [Finset.sum_eq_single i, indicator_of_mem hi]
  · rfl
  · intro j _ hji
    apply indicator_of_notMem
    intro hj
    exact hji (Subtype.ext (countablePartitionSet_of_mem j.property
      (show b x ∈ j.val from hj)).symm)
  · simp

/-- Finiteness of the one-step entropy implies that almost every realised
label has positive conditional probability. Its logarithm is integrable and
its mean is the negative of the one-step entropy. No finiteness or countability
of the label space and no ergodicity assumption are needed. -/
theorem information (hA : A ≤ mX) (hb : Measurable b)
    (hs : IsLUB (range (fun n => condEntropy μ A (finiteLabel μ hb n).cells)) h) :
    (∀ᵐ x ∂μ, 0 < (condExpKernel μ A x).real {y | b y = b x}) ∧
      Integrable (fun x => Real.log ((condExpKernel μ A x).real {y | b y = b x})) μ ∧
      (∫ x, Real.log ((condExpKernel μ A x).real {y | b y = b x}) ∂μ) = -h := by
  refine InfoLimit.infoLimit (p := fun n x => (condExpKernel μ A x).real (cylinder b n x))
    (pInf := fun x => (condExpKernel μ A x).real {y | b y = b x}) (ae_pos_cylinder hA hb)
    (Eventually.of_forall fun x _ _ hmn => measureReal_mono (cylinder_anti b x hmn))
    (Eventually.of_forall (tendsto_cylinder hb)) ?_ ?_
  · intro n
    have hi := integrable_condInfoFun hA (finiteLabel μ hb n)
    rw [← information_eq] at hi
    simpa only [Pi.neg_def, neg_neg] using hi.neg
  · have hint (n : ℕ) :
        (∫ x, -Real.log ((condExpKernel μ A x).real (cylinder b n x)) ∂μ) =
          condEntropy μ A (finiteLabel μ hb n).cells := by
      rw [information_eq hb n, integral_condInfoFun_eq_condEntropy hA]
    simp_rw [hint]
    exact hs

/-- From integrable one-step log mass to the mass rate of refined atoms. -/
theorem cylinder_rate_of_log {a : X → Y} (hT : Ergodic T μ) (ha : Measurable a)
    (hinc : mY.comap a ≤ (mY.comap a).comap T)
    (hpos : ∀ᵐ x ∂μ, 0 < mass μ T a x 1)
    (hint : Integrable (fun x => Real.log (mass μ T a x 1)) μ)
    (hmean : (∫ x, Real.log (mass μ T a x 1) ∂μ) = -h) :
    ∀ᵐ x ∂μ, GrowthTransport.HasRate (mass μ T a x) (-h) := by
  have hf := hT.toMeasurePreserving
  let g x := Real.log (mass μ T a x 1)
  have hlog : ∀ n : ℕ, ∀ᵐ x ∂μ, 0 < mass μ T a x n ∧
      Real.log (mass μ T a x n) = birkhoffSum T g n x := by
    intro n
    induction n with
    | zero =>
      filter_upwards [ae_mass_zero (μ := μ) ha T] with x hx
      simp [hx]
    | succ n ih =>
      filter_upwards [ae_succ hf ha hinc, hpos, hf.quasiMeasurePreserving.ae ih] with x hx hp hn
      change 0 < mass μ T a x 1 at hp
      rw [hx n, Real.log_mul hp.ne' hn.1.ne', hn.2, birkhoffSum_succ_apply']
      exact ⟨mul_pos hp hn.1, rfl⟩
  have hb := ErgodicTheory.tendsto_birkhoffAverage_ae_integral hT hint
  rw [hmean] at hb
  filter_upwards [hb, ae_all_iff.mpr hlog] with x hx hl
  refine ⟨Eventually.of_forall fun n => (hl n).1, hx.congr' ?_⟩
  filter_upwards with n
  rw [(hl n).2]
  rfl

/-- Logarithmic mass decay of the actual refined atoms. The label need not be
a finite or generating partition, and the transformation need not be invertible. -/
theorem cylinder_rate {a : X → Y} (hT : Ergodic T μ) (ha : Measurable a)
    (hinc : mY.comap a ≤ (mY.comap a).comap T)
    (hs : IsLUB (range (fun n => condEntropy μ (mY.comap a)
      (finiteLabel μ (ha.comp hT.toMeasurePreserving.measurable) n).cells)) h) :
    ∀ᵐ x ∂μ, GrowthTransport.HasRate (mass μ T a x) (-h) := by
  obtain ⟨hpos, hint, hmean⟩ :=
    information ha.comap_le (ha.comp hT.toMeasurePreserving.measurable) hs
  exact cylinder_rate_of_log hT ha hinc hpos hint hmean

end
end SmoothDynamicsErgodic
