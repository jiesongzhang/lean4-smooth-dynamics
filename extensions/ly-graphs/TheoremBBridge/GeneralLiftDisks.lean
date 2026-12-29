import PesinBridge.Entire

/-!
# Matched Pesin disks without a section

Both observations are defined on the extension with its given
ergodic measure. Their values are the center itself and its projection.
The rank comparison identifies the two tangent bands at the cut.
-/

open Filter MeasureTheory Set Bundle Manifold Module
open scoped ContDiff Manifold NNReal
open SmoothDynamics SmoothDynamics.Pesin SmoothDynamics.Frame SmoothDynamics.MatrixFlags
open RenormalisationCLT.Pesin SmoothDynamics.QuotientFlags

namespace InvariantGraphs

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "R(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

variable {d : ℕ} {N : Type} [MetricSpace N] [ChartedSpace E(d) N] [IsManifold I(d) ∞ N]
  [MeasurableSpace N] [BorelSpace N] [CompactSpace N] [ConnectedSpace N]
  [RiemannianBundle R(d,N)] [IsContMDiffRiemannianBundle I(d) ∞ E(d) R(d,N)]
  [IsRiemannianManifold I(d) N] {β a σ τ : ℝ}

private theorem band_bijective {U V : Type*}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    {A : Submodule ℝ U} {B : Submodule ℝ V} {q : U → V} (e : A ≃ₗ[ℝ] B)
    (h : ∀ u, (e u : V) = q u) : BijOn q A B := by
  refine ⟨fun u hu => ?_, fun u hu v hv huv => ?_, fun v hv => ?_⟩
  · rw [← h ⟨u, hu⟩]
    exact (e ⟨u, hu⟩).property
  · have hh : e ⟨u, hu⟩ = e ⟨v, hv⟩ := Subtype.ext ((h ⟨u, hu⟩).trans (huv.trans (h ⟨v, hv⟩).symm))
    exact congrArg Subtype.val (e.injective hh)
  · obtain ⟨u, hu⟩ := e.surjective ⟨v, hv⟩
    exact ⟨u, u.property, (h u).symm.trans (congrArg Subtype.val hu)⟩

variable {k : ℕ} {M : Type} [MetricSpace M] [ChartedSpace E(k) M] [IsManifold I(k) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [ConnectedSpace M]
  [RiemannianBundle R(k,M)] [IsContMDiffRiemannianBundle I(k) ∞ E(k) R(k,M)]
  [IsRiemannianManifold I(k) M]

set_option maxHeartbeats 1600000 in
/-- Both tangent spaces coincide with the corresponding fast bands, and
the derivative of the factor is a bijection between them. -/
theorem paired_factor_disks {α b : ℝ} (f : C1PlusHolderDiffeo I(k) M α)
    (F : C1PlusHolderDiffeo I(d) N β) (ν : Measure N) [IsProbabilityMeasure ν]
    (he : Ergodic F ν) {proj : N → M} {K : ℝ≥0}
    (hproj : LipschitzWith K proj) (hfac : Function.Semiconj proj F f)
    {mF m : ℝ → ℕ} (hsp : ∀ᵐ x ∂ν, SpectrumAt d k F.toHomeomorph.toEquiv
      f.toHomeomorph.toEquiv proj mF m x)
    (hb : IsGreatest {r | m r < mF r} b) (ha : 0 < m a) (hap : 0 < a) (hba : b < a) :
    ∃ σ τ : ℝ, max 0 b < σ ∧ σ < τ ∧ τ < a ∧ RankGap m σ a ∧ RankGap mF σ a ∧
      ∃ du dv : ℕ, 0 < du ∧ 0 < dv ∧ ∀ᵐ x ∂ν,
        ∃ (L : ImmersedLeaf I(k) M α) (P : ImmersedLeaf I(d) N β),
          L.dim = du ∧ P.dim = dv ∧ FastDisk I(k) f.toHomeomorph.toEquiv τ (proj x) L ∧
          FastDisk I(d) F.toHomeomorph.toEquiv τ x P ∧
          MapsTo proj (range P.param) (range L.param) ∧
          BijOn (mfderiv I(d) I(k) proj x)
            (range (mfderiv I(P.dim) I(d) P.param 0))
            (range (mfderiv I(L.dim) I(k) L.param 0)) := by
  obtain ⟨g, hg, hg'⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(k) ∞ E(k) R(k,M)).exists_contMDiff
  let : IsContinuousRiemannianBundle E(k) R(k,M) := ⟨g, hg.continuous, hg'⟩
  obtain ⟨y, hy⟩ := hsp.exists
  obtain ⟨s, hs, hgap⟩ := exists_rankGap_of_spectrum (Frame.choose k M) hy ha hap hba
  have hmult : m a ≤ mF a := by
    obtain ⟨_, _, _, _, _, _, hr, _⟩ := hy
    rw [hr a]
    exact Nat.le_add_right _ _
  have hup := hgap.lift hmult hb ((le_max_right _ _).trans hs.le)
  obtain ⟨t, hst, hta⟩ := exists_between hgap.1
  have ht := ((le_max_left _ _).trans_lt hs).trans hst
  let T := F.toHomeomorph.toMeasurableEquiv
  have hT : Ergodic T ν := he
  obtain ⟨du, hu, hL⟩ := fastDisk_observation hT f hproj.continuous.measurable
    hfac hgap ht hst hta (by
      filter_upwards [hsp] with x hx
      obtain ⟨_, V, _, hV, hdim, _⟩ := hx
      exact ⟨V, hV, fun i => (hdim i).2⟩)
  obtain ⟨dv, hv, hP⟩ := fastDisk_observation hT F (φ := id) measurable_id (fun _ => rfl) hup ht hst hta (by
    filter_upwards [hsp] with x hx
    obtain ⟨U, _, hU, _, hdim, _⟩ := hx
    exact ⟨U, hU, fun i => (hdim i).1⟩)
  refine ⟨s, t, hs, hst, hta, hgap, hup, du, dv, hu, hv, ?_⟩
  filter_upwards [hL, hP, hsp] with x hx hz hspec
  obtain ⟨L, hL₁, hL₂, hL₃⟩ := hx
  obtain ⟨P, hP₁, hP₂, hP₃⟩ := hz
  refine ⟨L, P, hL₁, hP₁, hL₂, hP₂, ?_, ?_⟩
  · have hh := FastLeaves.mapsTo_of_semiconj (T := F.toHomeomorph.toEquiv)
      (S := f.toHomeomorph.toEquiv) (τ := t) (x := x) hfac hproj
    rw [← hP₂.leaf, ← hL₂.leaf, fastLeaf_eq, fastLeaf_eq]
    exact hh
  · obtain ⟨U, V, hU, hV, hdim, _, _, hvert, hbij⟩ := hspec
    obtain ⟨e, he⟩ := hbij a (by
      rw [hvert]
      exact fun _ hr => (hb.2 hr).trans_lt hba)
    have hL₄ : range (mfderiv I(L.dim) I(k) L.param 0) = SetLike.coe (band V (Ici a)) := by
      exact hL₃ V hV fun i => (hdim i).2
    erw [hL₄, hP₃ U hU (fun i => (hdim i).1)]
    exact band_bijective (q := mfderiv I(d) I(k) proj x) e he

end InvariantGraphs
