import RenormalisationCLT.Pesin.VolumeConditionals
import SmoothDynamics.ConditionalTransport
import PesinBridge.MeasurableAnchor

/-!
# Absolute continuity from null sets on every fiber

An s-finite family of reference measures can be replaced by a uniformly
finite family with the same null sets. This allows absolute continuity
of the joint law to pass to the conditional measures, without assuming
sigma-finiteness of the ambient reference measure.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal
open RenormalisationCLT.Pesin
open SmoothDynamics.ConditionalPlaques SmoothDynamics.ConditionalTransport

namespace InvariantGraphs

/-- An s-finite kernel admits a uniformly finite kernel with exactly the
same null sets at every input. -/
theorem exists_finite_kernel_same_null {Y X : Type*} [MeasurableSpace Y]
    [MeasurableSpace X] (K : Kernel Y X) [IsSFiniteKernel K] :
    ∃ L : Kernel Y X, IsFiniteKernel L ∧ ∀ a s, L a s = 0 ↔ K a s = 0 := by
  obtain ⟨ε, hε, hsum⟩ := ENNReal.exists_pos_sum_of_countable' one_ne_zero ℕ
  let w (n : ℕ) := ε n * (K.seq n).bound⁻¹
  have hw (n : ℕ) : w n ≠ 0 :=
    mul_ne_zero (hε n).ne' (ENNReal.inv_ne_zero.mpr (K.seq n).bound_ne_top)
  let H (n : ℕ) : Kernel Y X := ⟨fun a => w n • K.seq n a, by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [smul_apply, smul_eq_mul]
    exact measurable_const.mul ((K.seq n).measurable_coe hs)⟩
  have hH (n : ℕ) (a : Y) (s : Set X) : H n a s = w n * K.seq n a s := by
    simp only [H, Kernel.coe_mk, smul_apply, smul_eq_mul]
  refine ⟨Kernel.sum H, ⟨1, ENNReal.one_lt_top, fun a => ?_⟩, fun a s => ?_⟩
  · rw [Kernel.sum_apply' _ _ MeasurableSet.univ]
    refine le_trans (tsum_le_tsum ?_) hsum.le
    intro n
    simp only [hH, w, mul_assoc]
    exact mul_le_of_le_one_right' ((mul_le_mul_right ((K.seq n).measure_le_bound a univ) _).trans
      (ENNReal.inv_mul_le_one _))
  · rw [Kernel.sum_apply, ← K.measure_sum_seq a, Measure.sum_apply_of_countable,
      Measure.sum_apply_of_countable, tsum_eq_zero_iff, tsum_eq_zero_iff]
    exact forall_congr' fun n => by rw [hH, mul_eq_zero, or_iff_right (hw n)]

/-- A measurable set null on every fiber is null for the original
measure. This implication suffices for absolute continuity of its laws,
provided a kernel realizes the reference restrictions almost surely. -/
theorem law_ac_of_label_fiber_domination {X Y : Type*}
    [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] [StandardBorelSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ] {a : X → Y}
    {K : Kernel Y X} [IsSFiniteKernel K] {ρ : Measure X} (ha : Measurable a)
    (hk : ∀ᵐ x ∂μ, K (a x) = ρ.restrict {y | a y = a x})
    (hdom : ∀ D : Set X, MeasurableSet D →
      (∀ b : Y, ρ (D ∩ {y | a y = b}) = 0) → μ D = 0) :
    ∀ᵐ x ∂μ, law μ a x ≪ ρ := by
  obtain ⟨L, hL, hnull⟩ := exists_finite_kernel_same_null K
  obtain ⟨u, _, hu⟩ := measurable_anchor ha hk
  have hlabel : ∀ᵐ b ∂μ.map a, K b = ρ.restrict {y | a y = b} := by
    filter_upwards [hu] with b hb
    simpa only [hb.1] using hb.2
  have hjoint : (μ.map a) ⊗ₘ condDistrib id a μ ≪ (μ.map a) ⊗ₘ L := by
    rw [compProd_map_condDistrib ha.aemeasurable measurable_id.aemeasurable]
    apply Measure.AbsolutelyContinuous.mk
    intro S hS hzero
    rw [Measure.compProd_apply hS, lintegral_eq_zero_iff
      (Kernel.measurable_kernel_prodMk_left (κ := L) hS)] at hzero
    have hsec : ∀ᵐ b ∂μ.map a, ρ ((Prod.mk b ⁻¹' S) ∩ {y | a y = b}) = 0 := by
      filter_upwards [hlabel, hzero] with b hb h0
      rw [← Measure.restrict_apply (measurable_prodMk_left hS), ← hb]
      exact (hnull _ _).mp h0
    obtain ⟨E, hsub, hE, hne⟩ := exists_measurable_superset_of_null (ae_iff.mp hsec)
    have hgood : ∀ᵐ x ∂μ, a x ∈ Eᶜ := by
      rw [Measure.map_apply ha hE] at hne
      exact ae_iff.mpr (by simpa [preimage] using hne)
    let g (x : X) := (a x, x)
    have hg : Measurable g := ha.prodMk measurable_id
    change μ.map g S = 0
    rw [Measure.map_apply hg hS]
    have heq : g ⁻¹' S =ᵐ[μ] (g ⁻¹' S) ∩ (a ⁻¹' Eᶜ) :=
      hgood.mono fun _ hx => (and_iff_left hx).symm
    rw [measure_congr heq]
    apply hdom _ ((hg hS).inter (ha hE.compl))
    intro b
    by_cases hb : b ∈ E
    · have hEmpty : ((g ⁻¹' S) ∩ (a ⁻¹' Eᶜ)) ∩ {y | a y = b} = ∅ := by
        apply eq_empty_of_forall_notMem
        rintro x ⟨⟨_, hx⟩, hax⟩
        exact hx ((show a x = b from hax).symm ▸ hb)
      rw [hEmpty, measure_empty]
    · have h0 : ρ ((Prod.mk b ⁻¹' S) ∩ {y | a y = b}) = 0 := by
        by_contra hn
        exact hb (hsub hn)
      refine measure_mono_null ?_ h0
      rintro x ⟨⟨hx, _⟩, hax⟩
      change a x = b at hax
      exact ⟨hax ▸ (show (a x, x) ∈ S from hx), hax⟩
  have hac := ae_of_ae_map ha.aemeasurable hjoint.kernel_of_compProd
  filter_upwards [hac, hk, ae_condDistrib_eq_map_law (μ := μ) measurable_id ha]
    with x hx he hlaw
  rw [Measure.map_id] at hlaw
  rw [← hlaw]
  refine hx.trans (Measure.AbsolutelyContinuous.mk fun s _ hs => ?_)
  apply (hnull _ _).mpr
  rw [he]
  exact Measure.absolutelyContinuous_restrict hs

/-- Conditional laws on the partition are absolutely continuous with
respect to the ambient reference measure tested separately on its atoms. -/
theorem law_ac_of_fiber_domination {X : Type*}
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [Nonempty X]
    {μ : Measure X} [IsProbabilityMeasure μ] {P : MeasurablePartition X}
    {K : Kernel (ℕ → Bool) X} [IsSFiniteKernel K] {ρ : Measure X}
    (hk : ∀ᵐ x ∂μ, K (P.index x) = ρ.restrict (P.atom x))
    (hdom : ∀ D : Set X, MeasurableSet D →
      (∀ a : ℕ → Bool, ρ (D ∩ {y | P.index y = a}) = 0) → μ D = 0) :
    ∀ᵐ x ∂μ, law μ P.index x ≪ ρ :=
  law_ac_of_label_fiber_domination (K := K) P.measurable_index hk hdom

end InvariantGraphs
