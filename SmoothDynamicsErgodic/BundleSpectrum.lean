/-
Copyright (c) 2026 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamicsErgodic.Tangent
public import SmoothDynamicsErgodic.ConstantRanks
public import SmoothDynamics.Submersion

/-!
# Oseledets splittings on manifolds and smooth quotients

For a single diffeomorphism, `oseledets_splitting` gives a measurable,
equivariant splitting with multiplicities independent of the point.
For a smooth quotient, `spectrum` compares the two tangent splittings along
any measurable observation intertwining the dynamics. Its exceptional set
is independent of the growth threshold.
-/

@[expose] public section

noncomputable section

open MeasureTheory ErgodicTheory Bundle Manifold Filter Module
open scoped Topology

namespace SmoothDynamics.Frame

open GrowthTransport ExactFlags QuotientFlags

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "T(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X ≃ᵐ X} {d n : ℕ} {M N : Type}
    [TopologicalSpace M] [MeasurableSpace M] [ChartedSpace E(d) M] [IsManifold I(d) 1 M]
    [RiemannianBundle T(d,M)]
    [TopologicalSpace N] [MeasurableSpace N] [ChartedSpace E(n) N] [IsManifold I(n) 1 N]
    [RiemannianBundle T(n,N)] {φ : X → N} {F : N ≃ N} {f : M ≃ M} {proj : N → M}

/-- Intrinsic content of the exact sequence at one point. The exponent
spaces are characterized by actual derivatives in both time directions. -/
def SpectrumAt (n d : ℕ) {N M : Type} [TopologicalSpace N] [TopologicalSpace M]
    [ChartedSpace E(n) N] [ChartedSpace E(d) M] [RiemannianBundle T(n,N)]
    [RiemannianBundle T(d,M)] (F : N ≃ N) (f : M ≃ M) (proj : N → M)
    (mF mf : ℝ → ℕ) (z : N) : Prop :=
  ∃ U V, TangentSplitting n F z U ∧ TangentSplitting d f (proj z) V ∧
    (∀ r, finrank ℝ (U r) = mF r ∧ finrank ℝ (V r) = mf r) ∧
    (∀ r, (U r).map (mfderiv I(n) I(d) proj z).toLinearMap = V r) ∧
    (∀ r, mF r = mf r + finrank ℝ
      (U r ⊓ LinearMap.ker (mfderiv I(n) I(d) proj z).toLinearMap : Submodule ℝ _)) ∧
    verticalRates n d F proj z = {r | mf r < mF r} ∧
    ∀ a : ℝ, (∀ r ∈ verticalRates n d F proj z, r < a) →
      ∃ e : band U (Set.Ici a) ≃ₗ[ℝ] band V (Set.Ici a),
        ∀ v, (e v : TangentSpace I(d) (proj z)) = mfderiv I(n) I(d) proj z v

section Local
variable {u : Choice n N} {l : Choice d M} {x : X}
    {U : ℝ → Submodule ℝ E(n)} {V : ℝ → Submodule ℝ E(d)} {mF mf : ℝ → ℕ}

private theorem support_of_ranks
    {A : X → Matrix (Fin n) (Fin n) ℝ} {B : X → Matrix (Fin d) (Fin d) ℝ}
    {p : X → E(n) →L[ℝ] E(d)}
    (h : ExactAt T A B p x U V)
    (hu : ∀ i, finrank ℝ (U i) = mF i) (hl : ∀ i, finrank ℝ (V i) = mf i) :
    {r | ∃ w ∈ LinearMap.ker (p x).toLinearMap, w ≠ 0 ∧ lambdaBar A T x w = r} =
    {r | mf r < mF r} := by
  ext r
  simp only [Set.mem_ofPred_eq, h.vertical, Ne, ← hu, ← hl, h.mult,
    ← Submodule.finrank_eq_zero]
  omega

/-- Transfer a regular matrix quotient to the two tangent spaces. -/
theorem intrinsic_of_exact
    (hF : ContMDiff I(n) I(n) 1 F) (hFi : ContMDiff I(n) I(n) 1 F.symm)
    (hf : ContMDiff I(d) I(d) 1 f) (hfi : ContMDiff I(d) I(d) 1 f.symm)
    (hfac : Function.Semiconj proj F f) (hφ : Function.Semiconj φ T F)
    (h : ExactAt T (gen u F ∘ φ) (gen l f ∘ (proj ∘ φ)) (mat u l proj ∘ φ) x U V)
    (hu : ∀ i, finrank ℝ (U i) = mF i) (hl : ∀ i, finrank ℝ (V i) = mf i) :
    SpectrumAt n d F f proj mF mf (φ x) := by
  have hu' := pull_regular u hF hFi hφ h.up
  have hl' := pull_regular l hf hfi (show Function.Semiconj (proj ∘ φ) T f from
    fun y => by simp only [Function.comp_apply, hφ y, hfac (φ y)]) h.base
  have he := pull_project (U := U) (V := V) (proj := proj) u l (φ x) h.projected
  have hrs (r) : finrank ℝ (pull u (φ x) U r) = mF r ∧
      finrank ℝ (pull l (proj (φ x)) V r) = mf r :=
    ⟨(rank_pull u (φ x) U r).trans (hu r), (rank_pull l (proj (φ x)) V r).trans (hl r)⟩
  have hv : verticalRates n d F proj (φ x) = {r | mf r < mF r} := by
    rw [vertical_eq u l hF hφ h.up]
    have heq := support_of_ranks h hu hl
    simp only [Function.comp_apply] at heq
    exact heq
  let : FiniteDimensional ℝ (TangentSpace I(n) (φ x)) :=
    (u.e (φ x)).symm.toLinearEquiv.finiteDimensional
  refine ⟨pull u (φ x) U, pull l (proj (φ x)) V, hu', hl', hrs, he, ?_, hv, ?_⟩
  · intro r
    rw [← (hrs r).1, ← (hrs r).2]
    exact multiplicity he r
  · intro a ha
    have hd : ∀ r ∈ Set.Ici a, Disjoint (pull u (φ x) U r)
        (LinearMap.ker (mfderiv I(n) I(d) proj (φ x)).toLinearMap) := by
      intro r hr
      rw [disjoint_iff]
      by_contra hne
      obtain ⟨v, hmem, hn⟩ := (Submodule.ne_bot_iff _).mp hne
      have hp := ((hu'.test r v).mp hmem.1).resolve_left hn
      exact (ha r ⟨v, hmem.2, hn, hp.1⟩).not_ge hr
    exact ⟨bandEquiv hl'.indep he _ hd, fun _ => rfl⟩

end Local

variable [T2Space M] [CompactSpace M] [BorelSpace M]
    [T2Space N] [CompactSpace N] [BorelSpace N]

/-- Compare the Lyapunov multiplicities in two given bounded Borel frames.
The ranks and the largest vertical exponent are chosen before the a.e. quantifier. -/
theorem spectrum_with_frames (u : Choice n N) (l : Choice d M) (hT : Ergodic T μ)
    (hF : ContMDiff I(n) I(n) 1 F) (hFi : ContMDiff I(n) I(n) 1 F.symm)
    (hf : ContMDiff I(d) I(d) 1 f) (hfi : ContMDiff I(d) I(d) 1 f.symm)
    (hp : ContMDiff I(n) I(d) 1 proj) (hs : ∀ z, Function.Surjective (mfderiv I(n) I(d) proj z))
    (hd : d < n) (hfac : Function.Semiconj proj F f)
    (hm : Measurable φ) (hφ : Function.Semiconj φ T F) :
    ∃ (mF mf : ℝ → ℕ) (b : ℝ), IsGreatest {r | mf r < mF r} b ∧
      ∀ᵐ x ∂μ, SpectrumAt n d F f proj mF mf (φ x) ∧
        IsGreatest (verticalRates n d F proj (φ x)) b := by
  let A := gen u F ∘ φ
  let B := gen l f ∘ (proj ∘ φ)
  let p := mat u l proj ∘ φ
  obtain ⟨hA, hmA, hIA, hiA⟩ := gen_spec u F hF hFi hm μ
  obtain ⟨hB, hmB, hIB, hiB⟩ := gen_spec l f hf hfi (hp.continuous.measurable.comp hm) μ
  obtain ⟨_, C, hc, hC⟩ := mat_spec u l hp
  have h := ae_result hT A B p hA hmA hIA hiA hB hmB hIB hiB
    (fun x => mat_surjective u l (φ x) (hs _))
    (fun x => mat_kernel u l proj (φ x) hd)
    (mat_semiconj u l hF hf hp hfac hφ) ⟨C, hc, fun x => hC (φ x)⟩
  obtain ⟨mF, hu⟩ := ae_ranks hT A hA hmA hIA hiA
  obtain ⟨mf, hl⟩ := ae_ranks hT B hB hmB hIB hiB
  have hex : ∃ b, IsGreatest {r | mf r < mF r} b := by
    obtain ⟨x, ⟨U, V, he, b, ht⟩, h₁, h₂⟩ := (h.and (hu.and hl)).exists
    exact ⟨b, (support_of_ranks he (h₁ U he.up) (h₂ V he.base)) ▸ ht⟩
  obtain ⟨b, hb⟩ := hex
  refine ⟨mF, mf, b, hb, ?_⟩
  filter_upwards [h, hu, hl] with x hx hxU hxV
  obtain ⟨U, V, he, _⟩ := hx
  have hrU := hxU U he.up
  have hrV := hxV V he.base
  refine ⟨intrinsic_of_exact hF hFi hf hfi hfac hφ he hrU hrV, ?_⟩
  rw [vertical_eq u l hF hφ he.up]
  exact (support_of_ranks he hrU hrV).symm ▸ hb

variable [IsContinuousRiemannianBundle E(d) T(d,M)]
    [IsContinuousRiemannianBundle E(n) T(n,N)]

/-- Lyapunov spectra for a submersion with positive-dimensional fibers.
The derivative of the submersion maps each exponent space onto the corresponding
space downstairs. Its restriction to the fast subspace is an isomorphism at any
threshold above the largest vertical exponent. -/
theorem spectrum (hT : Ergodic T μ)
    (hF : ContMDiff I(n) I(n) 1 F) (hFi : ContMDiff I(n) I(n) 1 F.symm)
    (hf : ContMDiff I(d) I(d) 1 f) (hfi : ContMDiff I(d) I(d) 1 f.symm)
    (hp : IsSubmersion I(n) I(d) 1 proj)
    (hd : d < n) (hfac : Function.Semiconj proj F f)
    (hm : Measurable φ) (hφ : Function.Semiconj φ T F) :
    ∃ (mF mf : ℝ → ℕ) (b : ℝ), IsGreatest {r | mf r < mF r} b ∧
      ∀ᵐ x ∂μ, SpectrumAt n d F f proj mF mf (φ x) ∧
        IsGreatest (verticalRates n d F proj (φ x)) b :=
  spectrum_with_frames (Frame.choose n N) (Frame.choose d M) hT hF hFi hf hfi
    hp.contMDiff (surjective_mfderiv hp) hd hfac hm hφ

open MatrixFlags

/-- A measurable, equivariant realization of the real-indexed regular splitting. -/
private theorem matrix_splitting (hT : Ergodic T μ) (A : X → Matrix (Fin n) (Fin n) ℝ)
    (ha : ∀ x, (A x).det ≠ 0) (hm : Measurable A)
    (hi : IntegrableLogNorm A μ) (hi' : IntegrableLogNorm (fun x => (A x)⁻¹) μ) :
    ∃ U : X → ℝ → Submodule ℝ E(n), (∀ r, MeasurableSubspace fun x => U x r) ∧
      ∀ᵐ x ∂μ, Regular T A x (U x) ∧
        ∀ r, (U x r).map (Matrix.toEuclideanCLM (𝕜 := ℝ) (A x)).toLinearMap = U (T x) r := by
  obtain ⟨k, l, V, hl, hV, hs⟩ := ErgodicTheory.oseledets_splitting hT A ha hm hi hi'
  let U := fun x => MatrixFlags.extend l (fun i => V i x)
  refine ⟨U, ?_, ?_⟩
  · intro r
    by_cases hr : r ∈ Set.range l
    · obtain ⟨i, rfl⟩ := hr
      simpa only [U, MatrixFlags.extend_eq hl.injective] using hV i
    · simp only [U, extend_missing hr]
      exact measurable_const
  filter_upwards [hs, ae_flags hT A ha hm hi hi',
    isUltrametricGrowth_lambdaBar hT ha hm hi hi'] with x hx hx' hg
  obtain ⟨hd, _, hmap, hlim⟩ := hx
  obtain ⟨W, ht, hind, hp, hr, hs⟩ := hx'
  refine ⟨?_, fun r => map_band hmap {i | l i = r}⟩
  have he : U x = W := by
    apply (hind.le_iff_eq_of_iSup_eq_top (extend_top (lam := l) hd.submodule_iSup_eq_top)).mp
    intro r v hv
    by_cases h : r ∈ Set.range l
    · obtain ⟨i, rfl⟩ := h
      rw [MatrixFlags.extend_eq hl.injective] at hv
      by_cases hn : v = 0
      · exact hn.symm ▸ (W (l i)).zero_mem
      obtain ⟨_, _, h₁, h₂, htest⟩ := hr v hn
      exact htest _ (tendsto_nhds_unique h₁.2 (hlim i v hv hn).1).le
        (tendsto_nhds_unique h₂.2 (hlim i v hv hn).2).le
    · rw [extend_missing h, Submodule.mem_bot] at hv
      exact hv.symm ▸ (W r).zero_mem
  rw [he]
  exact ⟨hg, ht, hind, hp, hr, hs⟩

/-- Two-sided Oseledets theorem for a C¹ diffeomorphism of a compact manifold
with a continuous Riemannian metric and an ergodic probability. The splitting
is measurable in the Borel frame `Frame.choose`. Its spaces are characterized
by forward and backward growth in the tangent norm and are equivariant under
the differential. The multiplicity of each real exponent is constant a.e. -/
theorem oseledets_splitting {ν : Measure N} [IsProbabilityMeasure ν]
    (he : Ergodic F ν) (hF : ContMDiff I(n) I(n) 1 F) (hFi : ContMDiff I(n) I(n) 1 F.symm) :
    ∃ (m : ℝ → ℕ) (W : ∀ z : N, ℝ → Submodule ℝ (TangentSpace I(n) z)),
      (∀ r, MeasurableSubspace fun z =>
        (W z r).map ((Frame.choose n N).e z).toLinearEquiv.toLinearMap) ∧
      ∀ᵐ z ∂ν, TangentSplitting n F z (W z) ∧ (∀ r, finrank ℝ (W z r) = m r) ∧
        ∀ r, (W z r).map (mfderiv I(n) I(n) F z).toLinearMap = W (F z) r := by
  let S : N ≃ᵐ N := ⟨F, he.measurable, hFi.continuous.measurable⟩
  let u := Frame.choose n N
  have hS : Ergodic S ν := he
  have hφ : Function.Semiconj (id : N → N) S F := fun _ => rfl
  obtain ⟨ha, hm, hi, hi'⟩ := gen_spec u F hF hFi measurable_id ν
  obtain ⟨U, hU, hs⟩ := matrix_splitting hS (gen u F ∘ id) ha hm hi hi'
  obtain ⟨m, hr⟩ := ae_ranks hS (gen u F ∘ id) ha hm hi hi'
  refine ⟨m, fun z => pull u z (U z), ?_, ?_⟩
  · intro r
    have hh (z : N) : (pull u z (U z) r).map (u.e z).toLinearEquiv.toLinearMap = U z r := by
      ext v
      rw [Submodule.mem_map_equiv, mem_pull]
      change u.e z ((u.e z).symm v) ∈ U z r ↔ v ∈ U z r
      rw [ContinuousLinearEquiv.apply_symm_apply]
    change MeasurableSubspace fun z => (pull u z (U z) r).map (u.e z).toLinearEquiv.toLinearMap
    simpa only [hh] using hU r
  filter_upwards [hs, hr] with z hz hz'
  refine ⟨pull_regular u hF hFi hφ hz.1,
    fun r => (rank_pull u z (U z) r).trans (hz' _ hz.1 r), ?_⟩
  apply pull_project (proj := F) u u z
  simpa only [S, MeasurableEquiv.coe_mk, Function.comp_apply, id_eq, to_gen] using hz.2

end SmoothDynamics.Frame
