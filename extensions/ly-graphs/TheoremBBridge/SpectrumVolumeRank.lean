import TheoremBBridge.SpectrumVolumeChart
import PesinBridge.Global
import SmoothDynamics.PartialGrowth

/-!
# Rank bounds from the fast tangent test

Choose a cut strictly inside a prescribed spectral gap. The fast disk
tangent space then contains the entire initial sum of Oseledets spaces.
The bound keeps multiplicities and applies to every positive level.
-/

open MeasureTheory Filter Manifold Bundle Set Module
open InvariantGraphs RenormalisationCLT.Pesin SmoothDynamics.Pesin
open SmoothDynamics.Frame SmoothDynamics.GrowthTransport
open scoped Topology ContDiff

namespace LedrappierYoung

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "TX(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

variable {d k : ℕ}

private theorem finrank_band {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {P : Fin k → Submodule ℝ V} (h : iSupIndep P) (S : Finset (Fin k)) :
    finrank ℝ (⨆ i ∈ S, P i : Submodule ℝ V) = ∑ i ∈ S, finrank ℝ (P i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hd : Disjoint (P i) (⨆ j ∈ S, P j) :=
      h.disjoint_biSup (show i ∉ (S : Set (Fin k)) from hi)
    have he := Submodule.finrank_sup_add_finrank_inf_eq (P i) (⨆ j ∈ S, P j)
    rw [hd.eq_bot] at he
    rw [Finset.iSup_insert, Finset.sum_insert hi, ← ih]
    simpa using he

variable {M : Type} [MetricSpace M] [MeasurableSpace M] [ChartedSpace E(d) M]
    [RiemannianBundle TX(d,M)] {μ : Measure M} {T : M ≃ᵐ M}
    {U : Set M} {lam : Fin k → ℝ} {W : ∀ x : M, Fin k → Submodule ℝ (TangentSpace I(d) x)}

/-- Identify the spectrum of the Pesin construction using the LY splitting. -/
theorem TangentSpectrum.exponentsAt_eq (S : TangentSpectrum μ T U lam W)
    {x : M} (hx : x ∈ U) : exponentsAt I(d) T x = range lam := by
  ext r
  constructor
  · rintro ⟨v, hv, hr⟩
    obtain ⟨i, hi⟩ := (S.rates x hx).forward v hv
    exact ⟨i, tendsto_nhds_unique hi.2 hr⟩
  · rintro ⟨i, rfl⟩
    obtain ⟨v, hv, hf, _⟩ := (S.rates x hx).realized i
    exact ⟨v, hv, hf.2⟩

/-- One fixed threshold works on the entire regular set. -/
theorem TangentSpectrum.cut (S : TangentSpectrum μ T U lam W)
    (j : Fin k) {b : ℝ} (hb : b < lam j) :
    ∃ t, b < t ∧ t < lam j ∧ ∀ᵐ x ∂μ, IsLeast (exponentsAt I(d) T x ∩ Ici t) (lam j) := by
  suffices h : ∃ t, b < t ∧ t < lam j ∧ ∀ i > j, lam i < t by
    obtain ⟨t, ht, htj, hg⟩ := h
    refine ⟨t, ht, htj, S.full.mono fun x hx => ?_⟩
    rw [S.exponentsAt_eq hx]
    refine ⟨⟨mem_range_self _, htj.le⟩, ?_⟩
    rintro _ ⟨⟨i, rfl⟩, hi⟩
    exact S.decreasing.antitone (le_of_not_gt fun hj => (hg i hj).not_ge hi)
  by_cases h : j.val + 1 < k
  · let l : Fin k := ⟨j.val + 1, h⟩
    obtain ⟨t, ht, htj⟩ := exists_between (max_lt hb (S.decreasing
      (show j < l from Fin.lt_def.mpr (Nat.lt_succ_self _))))
    have ht' := max_lt_iff.mp ht
    exact ⟨t, ht'.1, htj, fun i hi => (S.decreasing.antitone
      (show l ≤ i from Fin.le_def.mpr (Fin.lt_def.mp hi))).trans_lt ht'.2⟩
  · obtain ⟨t, ht, htj⟩ := exists_between hb
    exact ⟨t, ht, htj, fun i hi => (h ((show j.val + 1 ≤ i.val from
      Fin.lt_def.mp hi).trans_lt i.isLt)).elim⟩

variable [IsManifold I(d) ∞ M] {α : ℝ}

private theorem tangent_mem_disk (S : TangentSpectrum μ T U lam W)
    {x : M} (hx : x ∈ U) {L : ImmersedLeaf I(d) M α} {t : ℝ}
    (h : FastDisk I(d) T.toEquiv t x L) {i : Fin k} (hi : t < lam i)
    (v : TangentSpace I(d) x) (hv : v ∈ W x i) :
    v ∈ range (mfderiv 𝓘(ℝ, E(L.dim)) I(d) L.param 0) := by
  apply (h.tangent v).mpr
  obtain ⟨r, hr, hr'⟩ := exists_between hi
  refine ⟨r, hr, 1, zero_le_one, ?_⟩
  rcases ((S.rates x hx).test i v).mp hv with rfl | ⟨_, hneg⟩
  · refine .of_forall fun n => ?_
    rw [map_zero, norm_zero, one_mul]
    exact (Real.exp_pos _).le
  · simp only [one_mul]
    exact hneg.eventually_le_exp (neg_lt_neg hr')

variable [BorelSpace M] [CompactSpace M] [IsContinuousRiemannianBundle E(d) TX(d,M)]

/-- Counting multiplicities gives a lower bound on the dimension of
any fast disk at this point. -/
theorem TangentSpectrum.rank_le_disk (S : TangentSpectrum μ T U lam W)
    {x : M} (hx : x ∈ U) {L : ImmersedLeaf I(d) M α} {t : ℝ}
    (h : FastDisk I(d) T.toEquiv t x L) (j : Fin k) (ht : t < lam j) :
    ∑ i ∈ Finset.Iic j, finrank ℝ (W x i) ≤ L.dim := by
  let e := ((SmoothDynamics.Frame.choose d M).e x).toLinearEquiv
  let : FiniteDimensional ℝ (TangentSpace I(d) x) := e.symm.finiteDimensional
  let P : E(L.dim) →ₗ[ℝ] TangentSpace I(d) x :=
    (mfderiv 𝓘(ℝ, E(L.dim)) I(d) L.param 0).toLinearMap
  have hp : Function.Injective P := L.immersion 0
  have hin : (⨆ i ∈ Finset.Iic j, W x i) ≤ LinearMap.range P :=
    iSup₂_le fun i hi v hv => tangent_mem_disk S hx h
      (ht.trans_le (S.decreasing.antitone (Finset.mem_Iic.mp hi))) v hv
  rw [← finrank_band (S.rates x hx).indep]
  exact (Submodule.finrank_mono hin).trans_eq
    ((LinearMap.finrank_range_of_inj hp).trans finrank_euclideanSpace_fin)

variable [IsProbabilityMeasure μ] {q : ℕ} {A : ℕ → Label M} {δ : ℕ → ℝ}

omit [IsContinuousRiemannianBundle E(d) TX(d,M)] [RiemannianBundle TX(d,M)]
    [IsManifold I(d) ∞ M] in
/-- Telescope dimension increments up to an arbitrary positive level. -/
theorem UnstableFlag.sum_steps (H : UnstableFlag μ T U lam W q A δ)
    (j : Fin k) : ∑ i ∈ Finset.Iic j, (δ (i.val+1) - δ i.val) = δ (j.val+1) := by
  rw [← sub_zero (δ (j.val+1)), ← H.zero, ← Finset.sum_range_sub]
  apply Finset.sum_bij (fun i _ => i.val)
  · intro i hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Fin.le_def.mp (Finset.mem_Iic.mp hi)))
  · exact fun _ _ _ _ hij => Fin.ext hij
  · intro i hi
    have hij := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    exact ⟨⟨i, hij.trans_lt j.isLt⟩, Finset.mem_Iic.mpr (Fin.le_def.mpr hij), rfl⟩
  · exact fun _ _ => rfl

end LedrappierYoung
