import TheoremBBridge.SpectrumVolumeFubini
import LedrappierYoung.Nonpositive
import PesinBridge.IntrinsicArea

/-!
# The entropy sum for an absolutely continuous ergodic measure

Every positive level of a Ledrappier–Young flag has its full tangent
multiplicity. Even before excluding zero exponents, one positive
exponent forces a negative exponent by the same leafwise Fubini test.
-/

open MeasureTheory Filter Manifold Bundle Set Module ErgodicTheory ErgodicTheory.Entropy
open InvariantGraphs RenormalisationCLT.Pesin SmoothDynamics.Pesin SmoothDynamics.Frame
open scoped Topology ContDiff MeasureTheory

namespace LedrappierYoung

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "TX(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

variable {d k q : ℕ} {M : Type} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace E(d) M] [IsManifold I(d) ∞ M]
    [RiemannianBundle TX(d,M)] [IsContMDiffRiemannianBundle I(d) ∞ E(d) TX(d,M)]
    [IsRiemannianManifold I(d) M] {α : ℝ} {μ : Measure M} [IsProbabilityMeasure μ]
    {U : Set M} {lam : Fin k → ℝ} {W : ∀ x : M, Fin k → Submodule ℝ (TangentSpace I(d) x)}
    {A : ℕ → Label M} {δ : ℕ → ℝ}

private theorem volume_cut (f : C1PlusHolderDiffeo I(d) M α) (he : Ergodic f μ)
    (hv : μ ≪ (μH[(d : ℝ)] : Measure M))
    (S : TangentSpectrum μ f.toHomeomorph.toMeasurableEquiv U lam W)
    (j : Fin k) (b : ℝ) (hb : 0 ≤ b) (hbj : b < lam j) :
    ∃ (t : ℝ) (du : ℕ), b < t ∧ t < lam j ∧ 0 < du ∧
      FastFubini μ f.toHomeomorph.toEquiv t du ∧
      ∃ x ∈ U, ∃ L : ImmersedLeaf I(d) M α,
        L.dim = du ∧ FastDisk I(d) f.toHomeomorph.toEquiv t x L := by
  obtain ⟨t, hbt, htj, hg⟩ := S.cut j hbj
  obtain ⟨du, hdu, hf, _, htop, _⟩ :=
    fastFubini_of_spectrum f μ he (hb.trans_lt hbt) htj hg hv
  obtain ⟨x, hx, L, hdim, hL, _⟩ := (S.full.and htop).exists
  exact ⟨t, du, hbt, htj, hdu, hf, x, hx, L, hdim, hL⟩

/-- Every dimension increment in the unstable flag has full rank. -/
theorem UnstableFlag.pesin_step (f : C1PlusHolderDiffeo I(d) M α) (he : Ergodic f μ)
    (hv : μ ≪ (μH[(d : ℝ)] : Measure M))
    (S : TangentSpectrum μ f.toHomeomorph.toMeasurableEquiv U lam W)
    (H : UnstableFlag μ f.toHomeomorph.toMeasurableEquiv U lam W q A δ)
    (j : Fin k) (hj : 0 < lam j) (x : M) (hx : x ∈ U) :
    δ (j.val+1) - δ j.val = finrank ℝ (W x j) := by
  obtain ⟨g, hg, hg'⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(d) ∞ E(d) TX(d,M)).exists_contMDiff
  let : IsContinuousRiemannianBundle E(d) TX(d,M) := ⟨g, hg.continuous, hg'⟩
  exact H.step_of_fubini (α := α) S j hj
    (fun b hb => volume_cut f he hv S j b hb.le) x hx

/-- Pesin's entropy sum with all multiplicities read at any regular point. -/
theorem UnstableFlag.pesin_entropy (f : C1PlusHolderDiffeo I(d) M α) (he : Ergodic f μ)
    (hv : μ ≪ (μH[(d : ℝ)] : Measure M))
    (S : TangentSpectrum μ f.toHomeomorph.toMeasurableEquiv U lam W)
    (H : UnstableFlag μ f.toHomeomorph.toMeasurableEquiv U lam W q A δ)
    (x : M) (hx : x ∈ U) :
    ksEntropy μ f = ((∑ j : Fin k with 0 < lam j, lam j * finrank ℝ (W x j) : ℝ) : EReal) := by
  refine H.total.trans (congrArg (fun r : ℝ => (r : EReal)) (Finset.sum_congr rfl ?_))
  exact fun j hj => congrArg (lam j * ·) (H.pesin_step f he hv S j (Finset.mem_filter.mp hj).2 x hx)

/-- Ergodicity, volume absolute continuity and a positive exponent force
a negative exponent. This implication allows zero exponents. -/
theorem negative_exponent_of_volume (f : C1PlusHolderDiffeo I(d) M α) (he : Ergodic f μ)
    (hv : μ ≪ (μH[(d : ℝ)] : Measure M)) (hp : HasPositiveExponent I(d) f μ) :
    ksEntropy μ f ≠ 0 ∧ ∃ s < 0, ∀ᵐ x ∂μ, s ∈ exponentsAt I(d) f x := by
  obtain ⟨g, hg, hg'⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(d) ∞ E(d) TX(d,M)).exists_contMDiff
  let : IsContinuousRiemannianBundle E(d) TX(d,M) := ⟨g, hg.continuous, hg'⟩
  let T := f.toHomeomorph.toMeasurableEquiv
  obtain ⟨a, O, B, P⟩ := choose_metric_patches (d := d) (X := M)
  obtain ⟨n, r, E, rank, Y, R⟩ := derivative_splitting a (T := T) he f.holder.1 f.holder_symm.1
  have S := R.tangent_spectrum f.holder.1 f.holder_symm.1
  obtain ⟨x, hx, p, hxp, hp'⟩ := (S.full.and hp).exists
  obtain ⟨j, rfl⟩ := (S.exponentsAt_eq hx).subset hxp
  obtain ⟨t, du, ht, _, hdu, hf, _⟩ := volume_cut f he hv S j 0 le_rfl hp'
  have hne := entropy_ne_zero_of_fubini (T := T) ht hdu he.toMeasurePreserving hf
  have hn : ∃ i, r i < 0 := by
    by_contra! hn
    exact hne (R.one_sign_entropy P he f.holder.1 f.holder_symm.1
      (chartHolder_of_pesin f.holder f.β_pos f.β_le_one)
      (chartHolder_of_pesin f.holder_symm f.β_pos f.β_le_one) (.inr hn))
  obtain ⟨i, hi⟩ := hn
  exact ⟨hne, r i, hi, S.full.mono fun _ hy =>
    (S.exponentsAt_eq hy).symm.subset (mem_range_self i)⟩

/-- Entropy from a prescribed simple spectrum, with no flag data required. -/
theorem RatesRealized.pesin_entropy (f : C1PlusHolderDiffeo I(d) M α) (he : Ergodic f μ)
    (hv : μ ≪ (μH[(d : ℝ)] : Measure M)) {r : Fin d → ℝ}
    (h : RatesRealized d μ f r) (ha : StrictAnti r) (hn : ∀ i, r i ≠ 0) :
    ksEntropy μ f = ((∑ j : Fin d with 0 < r j, r j : ℝ) : EReal) := by
  obtain ⟨g, hg, hg'⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(d) ∞ E(d) TX(d,M)).exists_contMDiff
  let : IsContinuousRiemannianBundle E(d) TX(d,M) := ⟨g, hg.continuous, hg'⟩
  have h0 := h.noZeroRate (T := f.toHomeomorph.toMeasurableEquiv)
    ha hn he f.holder.1 f.holder_symm.1
  obtain ⟨V, P, m, L, D, S, H, hr⟩ := (formula_of_pesin f he h0).simple_of_realized ha h
  obtain ⟨x, hx⟩ := S.full.exists
  simpa only [hr x hx, Nat.cast_one, mul_one] using H.pesin_entropy f he hv S x hx

end LedrappierYoung
