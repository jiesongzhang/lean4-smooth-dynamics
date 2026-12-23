module

public import PesinBridge.EntropyRigidity
public import InvariantGraphs.Projection
import SmoothDynamics.FastLeaves
import SmoothDynamics.ConditionalTransport
import Mathlib.Dynamics.Ergodic.Conservative

/-!
# Increasing labels with backward asymptotic fibers generate

Conditioning on the whole future name gives a stationary pair of points
with the same label. By Poincaré recurrence the pair returns arbitrarily
close to its initial position under backward iteration. Since its two
coordinates approach each other, they must already coincide.
-/

@[expose] public section

open MeasureTheory MeasurableSpace ProbabilityTheory Set Filter
open SmoothDynamics.ConditionalTransport SmoothDynamics.ConditionalPlaques
open SmoothDynamics.ConditionalTower
open scoped Topology

namespace InvariantGraphs

/-- A stationary marginal and an equivariant kernel give a stationary pair. -/
theorem measurePreserving_pair_of_ae_map {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {g : X → X}
    (hg : MeasurePreserving g μ μ) (κ : Kernel X X) [IsMarkovKernel κ]
    (he : ∀ᵐ x ∂μ, (κ x).map g = κ (g x)) :
    MeasurePreserving (Prod.map g g) (μ ⊗ₘ κ) (μ ⊗ₘ κ) := by
  have hm := hg.measurable.prodMap hg.measurable
  refine ⟨hm, Measure.ext_prod fun {s t} hs ht => ?_⟩
  rw [Measure.map_apply hm (hs.prod ht), preimage_prod_map_prod,
    Measure.compProd_apply_prod (hg.measurable hs) (hg.measurable ht),
    Measure.compProd_apply_prod hs ht]
  have h := setLIntegral_map (μ := μ) hs (κ.measurable_coe ht) hg.measurable
  rw [hg.map_eq] at h
  rw [h]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [he] with x hx
  rw [← hx, Measure.map_apply hg.measurable ht]

private theorem future_comap_symm {X Y : Type*} [mY : MeasurableSpace Y]
    {a : X → Y} {f : X ≃ X} (hinc : mY.comap a ≤ (mY.comap a).comap f) :
    let m := MeasurableSpace.pi.comap (fun x (n : ℕ) => a (f^[n] x))
    m.comap f.symm = m := by
  let b (n : ℕ) := a ∘ f^[n]
  let m := MeasurableSpace.pi.comap (fun x n => b n x)
  have hmono : Monotone fun n => mY.comap (b n) := by
    refine monotone_nat_of_le_succ fun n => ?_
    simp only [b, Function.iterate_succ', ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hinc
  have h : m.comap f = m := by
    unfold m
    rw [comap_process_pi b, MeasurableSpace.comap_iSup, ← hmono.iSup_nat_add 1]
    exact iSup_congr fun n => by
      simp only [b, Function.iterate_succ, MeasurableSpace.comap_comp, Function.comp_assoc]
  change m.comap f.symm = m
  exact (congrArg (fun m' : MeasurableSpace X => m'.comap f.symm) h.symm).trans
    (by rw [MeasurableSpace.comap_comp, f.self_comp_symm, MeasurableSpace.comap_id])

variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [mY : MeasurableSpace Y] [StandardBorelSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ] {a : X → Y} {f : X ≃ X}

/-- Pointwise backward convergence inside almost every fiber of an increasing
label suffices for its nonnegative-time observations to separate points
on a Borel set of full measure. -/
theorem nameGenerates_of_backward_asymptotic [SecondCountableTopology X] [StandardBorelSpace X]
    (hf : MeasurePreserving f μ μ) (hi : Measurable f.symm) (ha : Measurable a)
    (hinc : mY.comap a ≤ (mY.comap a).comap f)
    (hasym : ∀ᵐ x ∂μ, ∀ y, a y = a x →
      Tendsto (fun n : ℕ => dist (f.symm^[n] x) (f.symm^[n] y)) atTop (𝓝 0)) :
    NameGenerates μ f a := by
  let d (x : X) (n : ℕ) := a (f^[n] x)
  have hd : Measurable d := measurable_pi_iff.mpr fun n => ha.comp (hf.measurable.iterate n)
  let κ := (condExpKernel μ (MeasurableSpace.pi.comap d)).comap id (measurable_id'' hd.comap_le)
  have hsi : MeasurePreserving f.symm μ μ :=
    MeasurePreserving.symm (⟨f, hf.measurable, hi⟩ : X ≃ᵐ X) hf
  have he : ∀ᵐ x ∂μ, (κ x).map f.symm = κ (f.symm x) := by
    have h := ae_map_condExpKernel hsi hd.comap_le
    rw [future_comap_symm hinc] at h
    exact h
  have hp := measurePreserving_pair_of_ae_map hsi κ he
  have hrec := Measure.ae_ae_of_ae_compProd hp.conservative.ae_frequently_mem_of_mem_nhds
  have hdiag : ∀ᵐ x ∂μ, ∀ᵐ y ∂law μ d x, y = x := by
    filter_upwards [hrec, hasym, ae_same_label hd] with x hr hx hs
    filter_upwards [hr, hs] with y hy hsame
    by_contra hne
    obtain ⟨r, hr₀, hr₁⟩ := exists_between (dist_pos.mpr (Ne.symm hne))
    have ht := hx y (congrFun hsame 0)
    have hu : {p : X × X | r < dist p.1 p.2} ∈ 𝓝 (x, y) :=
      (isOpen_lt continuous_const continuous_dist).mem_nhds hr₁
    obtain ⟨n, hn, hn'⟩ := ((hy _ hu).and_eventually (ht.eventually_lt_const hr₀)).exists
    rw [Prod.map_iterate] at hn
    exact (not_lt_of_ge hn'.le) hn
  obtain ⟨B, hB, hmeas, hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp hdiag)
  have hgood (x : X) (hx : x ∈ Bᶜ) : ∀ᵐ y ∂law μ d x, y = x := by
    by_contra h
    exact hx (hB h)
  refine ⟨Bᶜ, hmeas.compl, ?_, ?_⟩
  · simpa only [ae_iff, mem_compl_iff, not_not, ofPred_mem_eq] using hnull
  · intro x hx y hy hxy
    have hy' := hgood y hy
    rw [← law_eq_of_label_eq (μ := μ) (b := d) hxy] at hy'
    obtain ⟨z, hzx, hzy⟩ := ((hgood x hx).and hy').exists
    exact hzx.symm.trans hzy

/-- An increasing measurable label subordinate to fast leaves generates. -/
theorem nameGenerates_of_fast [CompactSpace X] {t : ℝ}
    (hf : MeasurePreserving f μ μ) (hi : Measurable f.symm) (ha : Measurable a)
    (hinc : mY.comap a ≤ (mY.comap a).comap f) (ht : 0 < t)
    (hsub : ∀ᵐ x ∂μ, ∀ y, a y = a x → y ∈ FastLeaf f t x) :
    NameGenerates μ f a := by
  refine nameGenerates_of_backward_asymptotic hf hi ha hinc ?_
  filter_upwards [hsub] with x hx y hy
  exact SmoothDynamics.FastLeaves.dist_tendsto_zero
    (SmoothDynamics.FastLeaves.mem_iff_exp_bound.mpr (hx y hy)) ht.le

end InvariantGraphs
