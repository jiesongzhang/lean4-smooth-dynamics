/-
Copyright (c) 2026 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamicsErgodic.MatrixFlags
public import SmoothDynamics.QuotientFlags

/-!
# Lyapunov splittings of matrix cocycles and their quotients

For two invertible matrix cocycles over the same ergodic system, a uniformly
bounded surjective intertwiner maps each exponent space onto its counterpart.
The kernel accounts for the full multiplicity difference. Above every vertical
rate, the projection induces a linear equivalence of the fast subspaces.
-/

@[expose] public section

open MeasureTheory Filter ErgodicTheory Module
open SmoothDynamics.GrowthTransport SmoothDynamics.QuotientFlags SmoothDynamics.MatrixFlags

namespace SmoothDynamics.ExactFlags

variable {X : Type} [MeasurableSpace X] {n d : ℕ}
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ᵐ X}
    {A : X → Matrix (Fin n) (Fin n) ℝ} {B : X → Matrix (Fin d) (Fin d) ℝ}
    {p : X → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin d)}

/-- The intertwining identity for the forward products. -/
theorem forward_comm
    (hcomm : ∀ x v, p (T x) (Matrix.toEuclideanCLM (𝕜 := ℝ) (A x) v) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (B x) (p x v))
    (x : X) (v : EuclideanSpace ℝ (Fin n)) (j : ℕ) :
    p (T^[j] x) (Matrix.toEuclideanCLM (𝕜 := ℝ) (cocycle A T j x) v) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (cocycle B T j x) (p x v) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', cocycle_succ', map_mul, mul_apply_eq_comp,
      hcomm, ih, cocycle_succ', map_mul, mul_apply_eq_comp]

/-- Inverting the intertwining identity at the preimage. -/
theorem backward_comm
    (ha : ∀ x, (A x).det ≠ 0) (hb : ∀ x, (B x).det ≠ 0)
    (hcomm : ∀ x v, p (T x) (Matrix.toEuclideanCLM (𝕜 := ℝ) (A x) v) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (B x) (p x v))
    (x : X) (v : EuclideanSpace ℝ (Fin n)) :
    p (T.symm x) (Matrix.toEuclideanCLM (𝕜 := ℝ) (backwardGen A T x) v) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (backwardGen B T x) (p x v) := by
  unfold backwardGen
  have hi := hcomm (T.symm x) (Matrix.toEuclideanCLM (𝕜 := ℝ) (A (T.symm x))⁻¹ v)
  rw [T.apply_symm_apply, ← mul_apply_eq_comp, ← map_mul, Matrix.mul_nonsing_inv _
    (Ne.isUnit (ha _)), map_one, one_apply_eq_self] at hi
  rw [hi, ← mul_apply_eq_comp, ← map_mul, Matrix.nonsing_inv_mul _
    (Ne.isUnit (hb _)), map_one, one_apply_eq_self]

/-- A uniform bound on the projection controls the forward norms along an orbit. -/
theorem forward_bound
    (hcomm : ∀ x v, p (T x) (Matrix.toEuclideanCLM (𝕜 := ℝ) (A x) v) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (B x) (p x v))
    (hbound : ∃ C : ℝ, 0 < C ∧ ∀ x, ‖p x‖ ≤ C)
    (x : X) (v : EuclideanSpace ℝ (Fin n)) :
    TemperedOver (forward B T x (p x v)) (forward A T x v) := by
  obtain ⟨C, hC, h⟩ := hbound
  refine ⟨fun _ ↦ C, hasRate_const hC, Eventually.of_forall fun j ↦ ?_⟩
  unfold forward
  rw [← forward_comm hcomm]
  exact ((p _).le_opNorm _).trans (mul_le_mul_of_nonneg_right (h _) (norm_nonneg _))

/-- Regularity with the full filtration on a real-indexed splitting. -/
structure Regular (T : X ≃ᵐ X) (A : X → Matrix (Fin n) (Fin n) ℝ) (x : X)
    (U : ℝ → Submodule ℝ (EuclideanSpace ℝ (Fin n))) : Prop where
  growth : IsUltrametricGrowth (lambdaBar A T x)
  total : iSup U = ⊤
  indep : iSupIndep U
  pure : ∀ i, ∀ v ∈ U i, v ≠ 0 →
    HasRate (forward A T x v) i ∧ HasRate (backward A T x v) (-i)
  rates : ∀ v, v ≠ 0 → ∃ r s, HasRate (forward A T x v) r ∧
    HasRate (backward A T x v) s ∧ ∀ i, r ≤ i → s ≤ -i → v ∈ U i
  slow : ∀ t, {v | v = 0 ∨ lambdaBar A T x v ≤ t} = ↑(band U (Set.Iic t))

section Linear
variable {F : Type*} [AddCommGroup F] [Module ℝ F] {g : F → ℝ}

/-- A strict flag is a subspace even when the threshold is an exponent. -/
private def strictSublevel (hg : IsUltrametricGrowth g) (t : ℝ) : Submodule ℝ F where
  carrier := {v | v = 0 ∨ g v < t}
  zero_mem' := .inl rfl
  add_mem' := by
    intro v w hv hw
    by_cases hv0 : v = 0
    · rwa [hv0, zero_add]
    by_cases hw0 : w = 0
    · rwa [hw0, add_zero]
    by_cases h0 : v + w = 0
    · exact .inl h0
    exact .inr ((hg.ultra v w hv0 hw0 h0).trans_lt
      (max_lt (Or.resolve_left hv hv0) (Or.resolve_left hw hw0)))
  smul_mem' := by
    intro c v hv
    by_cases hc : c = 0
    · exact .inl (by rw [hc, zero_smul])
    rcases hv with rfl | h
    · exact .inl (smul_zero _)
    exact .inr ((hg.scaling c v hc).trans_lt h)

/-- A nonzero homogeneous space is detected by a jump in the growth filtration. -/
private theorem pure_nontrivial {U : ℝ → Submodule ℝ F} (hg : IsUltrametricGrowth g)
    (hp : ∀ i, ∀ v ∈ U i, v ≠ 0 → g v = i)
    {v : F} (hv : v ≠ 0) (a : ℝ) (ha : g v = a) (hm : v ∈ band U (Set.Iic a)) :
    U a ≠ ⊥ := by
  intro he
  have hle : band U (Set.Iic a) ≤ strictSublevel hg a := by
    refine iSup₂_le fun i hi ↦ ?_
    rcases (show i ≤ a from hi).eq_or_lt with rfl | hia
    · rw [he]
      exact bot_le
    intro w hw
    by_cases hw0 : w = 0
    · exact .inl hw0
    exact .inr ((hp i w hw hw0).trans_lt hia)
  exact (ha.not_lt ((show v = 0 ∨ g v < a from hle hm).resolve_left hv))

/-- For a splitting, the dimension drop of a flag equals the multiplicity. -/
theorem rank_step [FiniteDimensional ℝ F] {U : ℝ → Submodule ℝ F}
    (hu : iSupIndep U) (a : ℝ) :
    finrank ℝ (band U (Set.Iic a)) - finrank ℝ (band U (Set.Iio a)) =
      finrank ℝ (U a) := by
  have he : band U (Set.Iic a) = U a ⊔ band U (Set.Iio a) := by
    refine le_antisymm (iSup₂_le fun i hi ↦ ?_)
      (sup_le (le_biSup U Set.self_mem_Iic) (band_mono U Set.Iio_subset_Iic_self))
    rcases (show i ≤ a from hi).eq_or_lt with rfl | hi'
    · exact le_sup_left
    exact (le_biSup U (show i ∈ Set.Iio a from hi')).trans le_sup_right
  have hd : Disjoint (U a) (band U (Set.Iio a)) :=
    hu.disjoint_biSup (show a ∉ Set.Iio a from (by simp))
  have h := Submodule.finrank_sup_add_finrank_inf_eq (U a) (band U (Set.Iio a))
  rw [hd.eq_bot, finrank_bot, add_zero] at h
  rw [he, h, Nat.add_sub_cancel]

end Linear

variable {x : X} {U : ℝ → Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {V : ℝ → Submodule ℝ (EuclideanSpace ℝ (Fin d))}

namespace Regular

theorem rate (h : Regular T A x U) (i : ℝ) (v) (hv : v ∈ U i) (hv0 : v ≠ 0) :
    lambdaBar A T x v = i := (h.pure i v hv hv0).1.2.limsup_eq

theorem slow_eq (h : Regular T A x U) (a : ℝ) :
    lambdaSublevel A T x a = band U (Set.Iic a) := by
  ext v
  rw [mem_lambdaSublevel h.growth]
  exact Set.ext_iff.mp (h.slow a) v

theorem mem_spectrum (h : Regular T A x U) (a : ℝ) :
    a ∈ lyapunovSpectrum A T x ↔ U a ≠ ⊥ := by
  rw [mem_lyapunovSpectrum h.growth]
  constructor
  · rintro ⟨v, hv, hv'⟩
    exact pure_nontrivial h.growth h.rate hv a hv'
      ((Set.ext_iff.mp (h.slow a) v).mp (.inr hv'.le))
  · intro hne
    obtain ⟨v, hvm, hv⟩ := (U a).ne_bot_iff.mp hne
    exact ⟨v, hv, h.rate a v hvm hv⟩

theorem strict_eq (h : Regular T A x U) (a : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    v ∈ band U (Set.Iio a) ↔ v = 0 ∨ lambdaBar A T x v < a := by
  have hle : band U (Set.Iio a) ≤ strictSublevel h.growth a := by
    refine iSup₂_le fun i hi w hw ↦ ?_
    by_cases hw0 : w = 0
    · exact .inl hw0
    exact .inr ((h.rate i w hw hw0).trans_lt hi)
  refine ⟨fun hx ↦ hle hx, ?_⟩
  rintro (rfl | hv)
  · exact Submodule.zero_mem _
  exact band_mono U (Set.Iic_subset_Iio.mpr hv)
    ((Set.ext_iff.mp (h.slow _) v).mp (.inr le_rfl))

theorem vertical (h : Regular T A x U) (hind : iSupIndep V)
    (hmap : ∀ i, (U i).map (p x).toLinearMap = V i) (a : ℝ) :
    (∃ v ∈ LinearMap.ker (p x).toLinearMap, v ≠ 0 ∧ lambdaBar A T x v = a) ↔
      U a ⊓ LinearMap.ker (p x).toLinearMap ≠ ⊥ := by
  constructor
  · rintro ⟨v, hvk, hv, hve⟩
    refine pure_nontrivial (U := fun i ↦ U i ⊓ LinearMap.ker (p x).toLinearMap)
      h.growth (fun i w hw ↦ h.rate i w hw.1) hv a hve ?_
    rw [← band_inf_ker hind hmap]
    exact ⟨(Set.ext_iff.mp (h.slow a) v).mp (.inr hve.le), hvk⟩
  · intro hne
    obtain ⟨v, hvm, hv⟩ := (Submodule.ne_bot_iff _).mp hne
    exact ⟨v, hvm.2, hv, h.rate a v hvm.1 hv⟩

end Regular

/-- The full splitting, identified quotient and vertical parts, including
the multiplicities of rates shared between base and kernel. -/
structure ExactAt (T : X ≃ᵐ X) (A : X → Matrix (Fin n) (Fin n) ℝ)
    (B : X → Matrix (Fin d) (Fin d) ℝ)
    (p : X → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin d)) (x : X)
    (U : ℝ → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (V : ℝ → Submodule ℝ (EuclideanSpace ℝ (Fin d))) : Prop where
  up : Regular T A x U
  base : Regular T B x V
  projected : ∀ i, (U i).map (p x).toLinearMap = V i
  vertical : ∀ i, (∃ v ∈ LinearMap.ker (p x).toLinearMap,
    v ≠ 0 ∧ lambdaBar A T x v = i) ↔ U i ⊓ LinearMap.ker (p x).toLinearMap ≠ ⊥
  mult : ∀ i, finrank ℝ (U i) = finrank ℝ (V i) +
    finrank ℝ (U i ⊓ LinearMap.ker (p x).toLinearMap : Submodule ℝ _)
  slow : ∀ t, (lambdaSublevel A T x t).map (p x).toLinearMap = lambdaSublevel B T x t

/-- Spectrum union including coincidences. See `ExactAt.mult` for the
multiplicity formula when a rate occurs both downstairs and vertically. -/
theorem ExactAt.mem_spectrum (h : ExactAt T A B p x U V) (a : ℝ) :
    a ∈ lyapunovSpectrum A T x ↔ a ∈ lyapunovSpectrum B T x ∨
      ∃ v ∈ LinearMap.ker (p x).toLinearMap, v ≠ 0 ∧ lambdaBar A T x v = a := by
  rw [h.up.mem_spectrum, h.base.mem_spectrum, h.vertical]
  exact Set.ext_iff.mp (support_eq_union h.projected) a

/-- Projection restricted to the entire fast flag is a linear equivalence
at every threshold above a bound for vertical growth. -/
noncomputable def ExactAt.fastEquiv (h : ExactAt T A B p x U V) {a b : ℝ}
    (hmax : ∀ v ∈ LinearMap.ker (p x).toLinearMap, v ≠ 0 → lambdaBar A T x v ≤ b)
    (hba : b < a) : band U (Set.Ici a) ≃ₗ[ℝ] band V (Set.Ici a) :=
  bandEquiv h.base.indep h.projected _ (by
    intro i hi
    rw [disjoint_iff]
    by_contra hne
    obtain ⟨v, hv, hn, he⟩ := (h.vertical i).mpr hne
    exact (hba.trans_le hi).not_ge (he ▸ hmax v hv hn))

/-- Exactness at a regular point and existence of the largest vertical exponent. -/
def Result (T : X ≃ᵐ X) (A : X → Matrix (Fin n) (Fin n) ℝ)
    (B : X → Matrix (Fin d) (Fin d) ℝ)
    (p : X → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin d)) (x : X) : Prop :=
  ∃ U V, ExactAt T A B p x U V ∧
    ∃ b, IsGreatest {r | ∃ v ∈ LinearMap.ker (p x).toLinearMap,
      v ≠ 0 ∧ lambdaBar A T x v = r} b

/-- Common regularity and spectral additivity for a bounded quotient of
invertible matrix cocycles. No invariant horizontal complement is required. -/
theorem ae_result (hT : Ergodic T μ)
    (A : X → Matrix (Fin n) (Fin n) ℝ) (B : X → Matrix (Fin d) (Fin d) ℝ)
    (p : X → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (ha : ∀ x, (A x).det ≠ 0) (hma : Measurable A)
    (hia : IntegrableLogNorm A μ) (hia' : IntegrableLogNorm (fun x ↦ (A x)⁻¹) μ)
    (hb : ∀ x, (B x).det ≠ 0) (hmb : Measurable B)
    (hib : IntegrableLogNorm B μ) (hib' : IntegrableLogNorm (fun x ↦ (B x)⁻¹) μ)
    (hp : ∀ x, Function.Surjective (p x)) (hk : ∀ x, LinearMap.ker (p x).toLinearMap ≠ ⊥)
    (hcomm : ∀ x v, p (T x) (Matrix.toEuclideanCLM (𝕜 := ℝ) (A x) v) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (B x) (p x v))
    (hbound : ∃ C : ℝ, 0 < C ∧ ∀ x, ‖p x‖ ≤ C) :
    ∀ᵐ x ∂μ, Result T A B p x := by
  filter_upwards [ae_flags hT A ha hma hia hia', ae_flags hT B hb hmb hib hib',
    isUltrametricGrowth_lambdaBar hT ha hma hia hia',
    isUltrametricGrowth_lambdaBar hT hb hmb hib hib'] with x hx hy hgA hgB
  obtain ⟨U, htU, hiU, hpU, hrU, hsU⟩ := hx
  obtain ⟨V, htV, hiV, hpV, hrV, hsV⟩ := hy
  have hu : Regular T A x U := ⟨hgA, htU, hiU, hpU, hrU, hsU⟩
  have hv : Regular T B x V := ⟨hgB, htV, hiV, hpV, hrV, hsV⟩
  have hmap : ∀ i, (U i).map (p x).toLinearMap = V i := by
    refine map_eq_of_growth (p := (p x).toLinearMap) (hp x) htU hiV hpU hrV
      (fun v _ ↦ ⟨forward_bound hcomm hbound x v, ?_⟩)
    rw [backward_eq, backward_eq]
    exact forward_bound (backward_comm ha hb hcomm) hbound x v
  have hex : ExactAt T A B p x U V := by
    refine ⟨hu, hv, hmap, hu.vertical hiV hmap, multiplicity hmap, fun t ↦ ?_⟩
    rw [hu.slow_eq, hv.slow_eq, map_band hmap]
  have hfin : Set.Finite {r | ∃ v ∈ LinearMap.ker (p x).toLinearMap,
      v ≠ 0 ∧ lambdaBar A T x v = r} := by
    apply (lyapunovSpectrum A T x).finite_toSet.subset
    rintro _ ⟨v, _, hv, rfl⟩
    exact lambdaBar_mem_lyapunovSpectrum hgA hv
  obtain ⟨w, hw, hn⟩ := (Submodule.ne_bot_iff _).mp (hk x)
  exact ⟨U, V, hex, hfin.isCompact.exists_isGreatest ⟨_, w, hw, hn, rfl⟩⟩

end SmoothDynamics.ExactFlags
