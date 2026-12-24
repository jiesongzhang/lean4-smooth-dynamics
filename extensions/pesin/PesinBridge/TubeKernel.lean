import RenormalisationCLT.Pesin.Defs.SRB
import PesinBridge.MeasurableAnchor
import PesinBridge.CompactHausdorff
import PesinBridge.TubeDistance

/-!
# A reference kernel on tube-bounded atoms

The ambient measure need not be sigma-finite. On a common conull Borel
set its restrictions to fixed-radius tubes give pointwise finite kernels.
For each test set, evaluating these kernels on the atom and taking the
supremum over integer radii recovers the full restriction to that atom.
Finally a measurable choice of centers gives a kernel on the index space.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory
open RenormalisationCLT.Pesin

namespace InvariantGraphs

/-- A kernel with finite mass at every input is s-finite, even without
a uniform bound. Rescale by one plus the mass and restore that factor
using a finite density. -/
theorem isSFiniteKernel_of_pointwise_finite {Y X : Type*}
    [MeasurableSpace Y] [MeasurableSpace X] (K : Kernel Y X)
    (hK : ∀ y, K y univ ≠ ∞) : IsSFiniteKernel K := by
  let c (y : Y) := K y univ + 1
  have hc : Measurable c := (K.measurable_coe MeasurableSet.univ).add measurable_const
  have hcfin (y : Y) : c y ≠ ∞ := ENNReal.add_ne_top.mpr ⟨hK y, ENNReal.one_ne_top⟩
  have hcpos (y : Y) : c y ≠ 0 := (zero_lt_one.trans_le (le_add_self : 1 ≤ c y)).ne'
  let L : Kernel Y X := ⟨fun y => (c y)⁻¹ • K y, by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [smul_apply, smul_eq_mul]
    exact hc.inv.mul (K.measurable_coe hs)⟩
  have : IsFiniteKernel L := by
    refine ⟨1, ENNReal.one_lt_top, fun y => ?_⟩
    change ((c y)⁻¹ • K y) univ ≤ 1
    rw [smul_apply, smul_eq_mul]
    exact (mul_le_mul_right (show K y univ ≤ c y from le_self_add) _).trans
      (ENNReal.inv_mul_le_one _)
  let w (y : Y) (_ : X) := c y
  have hw : Measurable (Function.uncurry w) := hc.comp measurable_fst
  have he : L.withDensity w = K := by
    refine Kernel.ext fun y => ?_
    rw [Kernel.withDensity_apply L hw]
    change (((c y)⁻¹ • K y) : Measure X).withDensity (fun _ => c y) = K y
    rw [withDensity_const, smul_smul, ENNReal.mul_inv_cancel (hcpos y) (hcfin y), one_smul]
  exact he ▸ Kernel.IsSFiniteKernel.withDensity L (f := w) (fun y _ => hcfin y)

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {f : X ≃ X} {t : ℝ} {H : Measure X} {G : Set X}

/-- Closed sections give measurable tube restrictions wherever their
mass is finite. We set the measure to zero outside the good set. -/
private theorem measurable_tube_restriction (hi : Continuous f.symm)
    (hclosed : ∀ S : Set (X × X), IsClosed S → Measurable fun x => H {y | (x, y) ∈ S})
    (hG : MeasurableSet G) (R : ℝ) (hf : ∀ x ∈ G, H (Tube f t R x) ≠ ∞) :
    Measurable (G.indicator fun x => H.restrict (Tube f t R x)) := by
  let M := G.indicator fun x => H.restrict (Tube f t R x)
  have hfin : ∀ x, IsFiniteMeasure (M x) := by
    intro x
    by_cases hx : x ∈ G
    · refine ⟨?_⟩
      simp only [M, indicator_of_mem hx, Measure.restrict_apply_univ]
      exact lt_top_iff_ne_top.mpr (hf x hx)
    · simp only [M, indicator_of_notMem hx]
      infer_instance
  have htest (s : Set X) (hs : IsClosed s) : Measurable fun x => M x s := by
    have hm := hclosed _ ((hs.preimage continuous_snd).inter (isClosed_tube hi t R))
    have he : (fun x => M x s) = G.indicator (fun x => H (s ∩ Tube f t R x)) := by
      funext x
      by_cases hx : x ∈ G
      · simp only [M, indicator_of_mem hx, Measure.restrict_apply hs.measurableSet]
      · simp [M, hx]
    rw [he]
    exact hm.indicator hG
  exact Measurable.measure_of_isPiSystem (μ := M)
    (BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed)
    isPiSystem_isClosed htest (htest _ isClosed_univ)

/-- On the good set, testing a full atom amounts to testing all
integer-radius tubes intersected with that atom. -/
private theorem measurable_atom_restriction (hi : Continuous f.symm)
    (hclosed : ∀ S : Set (X × X), IsClosed S → Measurable fun x => H {y | (x, y) ∈ S})
    (hG : MeasurableSet G) (P : MeasurablePartition X)
    (hb : ∀ x ∈ G, ∃ R : ℝ, P.atom x ⊆ Tube f t R x)
    (hf : ∀ x ∈ G, ∀ R : ℝ, H (Tube f t R x) ≠ ∞) :
    Measurable (G.indicator fun x => H.restrict (P.atom x)) := by
  let K (n : ℕ) : Kernel X X := ⟨G.indicator (fun x => H.restrict (Tube f t n x)),
    measurable_tube_restriction hi hclosed hG n (fun x hx => hf x hx n)⟩
  have hK : ∀ n, IsSFiniteKernel (K n) := by
    intro n
    apply isSFiniteKernel_of_pointwise_finite
    intro x
    by_cases hx : x ∈ G
    · simpa only [K, Kernel.coe_mk, indicator_of_mem hx, Measure.restrict_apply_univ]
        using hf x hx n
    · simp [K, hx]
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have hrel : MeasurableSet {p : X × X | p.2 ∈ s ∧ P.index p.2 = P.index p.1} :=
    (measurable_snd hs).inter (measurableSet_eq_fun
      (P.measurable_index.comp measurable_snd) (P.measurable_index.comp measurable_fst))
  have hm (n : ℕ) : Measurable fun x => K n x (s ∩ P.atom x) :=
    Kernel.measurable_kernel_prodMk_left (κ := K n) hrel
  have he : (fun x => (G.indicator (fun z => H.restrict (P.atom z)) x) s) =
      fun x => ⨆ n, K n x (s ∩ P.atom x) := by
    funext x
    by_cases hx : x ∈ G
    · simp only [K, Kernel.coe_mk, indicator_of_mem hx, Measure.restrict_apply hs]
      obtain ⟨R, hR⟩ := hb x hx
      obtain ⟨n, hn⟩ := exists_nat_ge R
      refine le_antisymm ?_ (iSup_le fun i => Measure.restrict_le_self _)
      refine le_iSup_of_le n (le_of_eq ?_)
      exact (H.restrict_eq_self (inter_subset_right.trans (hR.trans (tube_mono hn)))).symm
    · simp [K, hx]
  rw [he]
  exact Measurable.iSup hm

variable [CompactSpace X] [Nonempty X]

/-- A reference measure with measurable closed section masses induces
a kernel on the labels, provided almost every atom fits inside a tube
and the tubes at almost every center have finite mass. -/
theorem exists_tube_reference_kernel (hi : Continuous f.symm)
    (μ : Measure X) [IsProbabilityMeasure μ] (P : MeasurablePartition X) (t : ℝ)
    (hclosed : ∀ S : Set (X × X), IsClosed S → Measurable fun x => H {y | (x, y) ∈ S})
    (hb : ∀ᵐ x ∂μ, ∃ R : ℝ, P.atom x ⊆ Tube f t R x)
    (hf : ∀ᵐ x ∂μ, ∀ R : ℝ, H (Tube f t R x) ≠ ∞) :
    ∃ K : Kernel (ℕ → Bool) X, IsSFiniteKernel K ∧
      ∀ᵐ x ∂μ, K (P.index x) = H.restrict (P.atom x) := by
  obtain ⟨D, hsub, hD, hzero⟩ := exists_measurable_superset_of_null (ae_iff.mp (hb.and hf))
  have hG : ∀ᵐ x ∂μ, x ∈ Dᶜ := ae_iff.mpr (by simpa using hzero)
  have hg (x : X) (hx : x ∈ Dᶜ) : (∃ R : ℝ, P.atom x ⊆ Tube f t R x) ∧
      ∀ R : ℝ, H (Tube f t R x) ≠ ∞ := by
    by_contra hn
    exact hx (hsub hn)
  let L : Kernel X X := ⟨Dᶜ.indicator (fun x => H.restrict (P.atom x)),
    measurable_atom_restriction hi hclosed hD.compl P (fun x hx => (hg x hx).1)
      (fun x hx => (hg x hx).2)⟩
  have hL : IsSFiniteKernel L := by
    apply isSFiniteKernel_of_pointwise_finite
    intro x
    by_cases hx : x ∈ Dᶜ
    · obtain ⟨⟨R, hR⟩, hfin⟩ := hg x hx
      simp only [L, Kernel.coe_mk, indicator_of_mem hx, Measure.restrict_apply_univ]
      exact ne_top_of_le_ne_top (hfin R) (measure_mono hR)
    · simp only [L, Kernel.coe_mk, indicator_of_notMem hx, FunLike.coe_zero, Pi.zero_apply]
      exact ENNReal.zero_ne_top
  obtain ⟨b, hm, hrep⟩ := measurable_anchor P.measurable_index hG
  refine ⟨L.comap b hm, inferInstance, ?_⟩
  filter_upwards [ae_of_ae_map P.measurable_index.aemeasurable hrep] with x hx
  rw [Kernel.comap_apply]
  simp only [L, Kernel.coe_mk, indicator_of_mem hx.2, (P.atom_eq_iff _ _).mpr hx.1]

/-- Hausdorff volume restricted to almost every atom is represented by
an s-finite kernel on the partition labels. -/
theorem exists_hausdorff_kernel (hi : Continuous f.symm)
    (μ : Measure X) [IsProbabilityMeasure μ] (P : MeasurablePartition X)
    (t : ℝ) {d : ℝ} (hd : 0 < d)
    (hb : ∀ᵐ x ∂μ, ∃ R : ℝ, P.atom x ⊆ Tube f t R x)
    (hf : ∀ᵐ x ∂μ, ∀ R : ℝ, (μH[d] : Measure X) (Tube f t R x) ≠ ∞) :
    ∃ K : Kernel (ℕ → Bool) X, IsSFiniteKernel K ∧
      ∀ᵐ x ∂μ, K (P.index x) = (μH[d] : Measure X).restrict (P.atom x) :=
  exists_tube_reference_kernel hi μ P t (fun _ hS => measurable_hausdorff_fiber hS hd) hb hf

end InvariantGraphs
