import TheoremBBridge.SpectrumVolumeMass
import TheoremBBridge.SpectrumVolumeRank
import PesinBridge.FastFubini

/-!
# Full increments from Fubini on the fast leaves

A Fubini theorem with leaf dimension at least the sum of the first
multiplicities forces every step up to that cut to have full dimension.
The disk is needed at only one regular point for this rank comparison.
-/

open MeasureTheory Filter Manifold Bundle Set Module ErgodicTheory.Entropy
open InvariantGraphs RenormalisationCLT.Pesin SmoothDynamics.Pesin
open scoped Topology ContDiff MeasureTheory

namespace LedrappierYoung

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "TX(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

variable {M : Type} [MetricSpace M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    {μ : Measure M} [IsProbabilityMeasure μ] {T : M ≃ᵐ M}

omit [CompactSpace M] in
private theorem contradiction_of_fubini {du : ℕ} {t : ℝ}
    (hf : FastFubini μ T.toEquiv t du)
    (h : ∃ D : Set M, MeasurableSet D ∧ (∀ᵐ x ∂μ, x ∈ D) ∧
      ∀ x, (μH[(du : ℝ)] : Measure M) (D ∩ FastLeaf T.toEquiv t x) = 0) : False := by
  obtain ⟨D, hm, hd, hD⟩ := h
  obtain ⟨x, hx, hx'⟩ := (hd.and (measure_eq_zero_iff_ae_notMem.mp (hf D hm hD))).exists
  exact hx' hx

/-- Positive-dimensional Fubini rules out zero entropy, including in
the presence of zero rates elsewhere in the spectrum. -/
theorem entropy_ne_zero_of_fubini {du : ℕ} {t : ℝ} (ht : 0 < t) (hu : 0 < du)
    (hT : MeasurePreserving T μ μ) (hf : FastFubini μ T.toEquiv t du) : ksEntropy μ T ≠ 0 :=
  fun hz => contradiction_of_fubini (T := T) hf
    (fast_null_of_zero_entropy (T := T.toEquiv) ht hu hT (hT.symm T) hz)

variable {d k q : ℕ} [ChartedSpace E(d) M] [RiemannianBundle TX(d,M)]
    [IsManifold I(d) ∞ M] [IsContinuousRiemannianBundle E(d) TX(d,M)]
    {U : Set M} {lam : Fin k → ℝ} {W : ∀ x : M, Fin k → Submodule ℝ (TangentSpace I(d) x)}
    {A : ℕ → Label M} {δ : ℕ → ℝ} {α : ℝ}

/-- A local Fubini hypothesis only at this one exponent suffices. -/
theorem UnstableFlag.step_of_fubini (H : UnstableFlag μ T U lam W q A δ)
    (S : TangentSpectrum μ T U lam W) (j : Fin k) (hj : 0 < lam j)
    (hv : ∀ b : ℝ, 0 < b → b < lam j → ∃ (t : ℝ) (du : ℕ),
      b < t ∧ t < lam j ∧ 0 < du ∧ FastFubini μ T.toEquiv t du ∧
      ∃ x ∈ U, ∃ L : ImmersedLeaf I(d) M α, L.dim = du ∧ FastDisk I(d) T.toEquiv t x L)
    (x : M) (hx : x ∈ U) :
    δ (j.val+1) - δ j.val = finrank ℝ (W x j) := by
  obtain ⟨Y, b, hY, hb, hbj, hs, _⟩ := (H.intrinsic j hj).1
  obtain ⟨t, du, hbt, htj, hdu, hf, y, hy, L, hdim, hdisk⟩ := hv b hb hbj
  have hl : (du : ℝ) ≤ δ (j.val+1) := by
    by_contra! h
    have he := H.exact.mono fun _ hu => hu _ (Nat.succ_pos j.val) ((H.positive j).mp hj)
    exact contradiction_of_fubini (T := T) hf
      (fast_null_of_dimension_lt hY hs hbt he hdu h)
  have hsum : ∑ i ∈ Finset.Iic j, (finrank ℝ (W y i) : ℝ) ≤ δ (j.val+1) := by
    apply le_trans _ hl
    exact_mod_cast (S.rank_le_disk hy hdisk j htj).trans_eq hdim
  let g : Fin k → ℝ := fun i => δ (i.val+1) - δ i.val
  let f : Fin k → ℝ := fun i => finrank ℝ (W y i)
  have hstep : ∀ i ∈ Finset.Iic j, g i ≤ f i := fun i hi =>
    (H.step i (hj.trans_le (S.decreasing.antitone (Finset.mem_Iic.mp hi)))).2.1 y hy
  have heq : ∑ i ∈ Finset.Iic j, g i = ∑ i ∈ Finset.Iic j, f i :=
    le_antisymm (Finset.sum_le_sum hstep) (hsum.trans_eq (H.sum_steps j).symm)
  have hxy := S.ranks x hx y hy {j}
  rw [← Finset.sup_eq_iSup, ← Finset.sup_eq_iSup, Finset.sup_singleton,
    Finset.sup_singleton] at hxy
  rw [hxy]
  exact (Finset.sum_eq_sum_iff_of_le hstep).mp heq j (Finset.mem_Iic.mpr le_rfl)

end LedrappierYoung
