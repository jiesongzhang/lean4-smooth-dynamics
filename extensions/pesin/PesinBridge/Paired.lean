import PesinBridge.Global
import PesinBridge.Band
import PesinBridge.Support

/-!
# Common fast leaves for an invariant section

An invariant section is used as a measurable observation. Its derivative
is never assumed. The common spectral gap is read from the multiplicities
of the base and total derivative cocycles.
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

set_option maxHeartbeats 850000 in
/-- Transfer a rank gap along a semiconjugacy to a fast leaf at the observed
point. We use the a.e. constant spectrum of the pushforward probability. -/
theorem fastDisk_observation {X : Type} [MeasurableSpace X] {T : X ≃ᵐ X}
    {μ : Measure X} [IsProbabilityMeasure μ] (he : Ergodic T μ)
    (F : C1PlusHolderDiffeo I(d) N β) {φ : X → N} (hm : Measurable φ)
    (hφ : Function.Semiconj φ T F) {m : ℝ → ℕ} (hg : RankGap m σ a)
    (ht : 0 < τ) (hs : σ < τ) (ha : τ < a)
    (hr : ∀ᵐ x ∂μ, ∃ W, TangentSplitting d F.toHomeomorph.toEquiv (φ x) W ∧
      ∀ i, finrank ℝ (W i) = m i) :
    ∃ du : ℕ, 0 < du ∧ ∀ᵐ x ∂μ, ∃ L : ImmersedLeaf I(d) N β, L.dim = du ∧
      FastDisk I(d) F.toHomeomorph.toEquiv τ (φ x) L ∧
      ∀ W, TangentSplitting d F.toHomeomorph.toEquiv (φ x) W →
        (∀ i, finrank ℝ (W i) = m i) →
        range (mfderiv I(L.dim) I(d) L.param 0) = SetLike.coe (band W (Ici a)) := by
  obtain ⟨g, hg₀, hg₁⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(d) ∞ E(d) R(d,N)).exists_contMDiff
  let : IsContinuousRiemannianBundle E(d) R(d,N) := ⟨g, hg₀.continuous, hg₁⟩
  let u := Frame.choose d N
  let f := F.toHomeomorph.toEquiv
  have hf : ContMDiff I(d) I(d) 1 f := F.holder.1
  have hi : ContMDiff I(d) I(d) 1 f.symm := F.holder_symm.1
  have hφ' : Function.Semiconj φ T f := hφ
  have hmp : MeasurePreserving φ μ (μ.map φ) := ⟨hm, rfl⟩
  have : IsProbabilityMeasure (μ.map φ) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have he' : Ergodic F (μ.map φ) :=
    hmp.ergodic_of_ergodic_semiconj he F.toHomeomorph.continuous.measurable hφ
  obtain ⟨n, rates, _, hsp⟩ := exists_ae_lyapunov_spectrum F.toDiffeomorph (μ.map φ) he'
  change ∀ᵐ z ∂μ.map φ, exponentsAt I(d) F z = range rates at hsp
  obtain ⟨x, ⟨W, hW, hdim⟩, hfull, hex⟩ :=
    (hr.and ((ae_rank_support u he hf hi hm hφ').and (ae_of_ae_map hm.aemeasurable hsp))).exists
  have hleast : IsLeast (range rates ∩ Ioi σ) a := by
    rw [← hex]
    refine ⟨⟨(hfull W hW a).mpr (by rw [hdim]; exact hg.2.1), hg.1⟩, ?_⟩
    rintro c ⟨hc, hc'⟩
    exact hg.2.2 c hc' (by rw [← hdim]; exact (hfull W hW c).mp hc)
  obtain ⟨du, hu, hL⟩ := fastLeaf_gap_control F (μ.map φ) he' ht hs ha (by
    filter_upwards [hsp] with z hz
    rwa [hz])
  refine ⟨du, hu, ?_⟩
  filter_upwards [ae_of_ae_map hm.aemeasurable hL,
    ae_fast_band u he hf hi hm hφ'] with y hy hband
  obtain ⟨L, hd, hc⟩ := hy
  refine ⟨L, hd, hc, fun W hW hdim => ?_⟩
  exact Set.ext fun v => (hc.tangent v).trans (hband W hW m hdim σ τ a hg hs ha v).symm

theorem fastLeaf_observation {X : Type} [MeasurableSpace X] {T : X ≃ᵐ X}
    {μ : Measure X} [IsProbabilityMeasure μ] (he : Ergodic T μ)
    (F : C1PlusHolderDiffeo I(d) N β) {φ : X → N} (hm : Measurable φ)
    (hφ : Function.Semiconj φ T F) {m : ℝ → ℕ} (hg : RankGap m σ a)
    (ht : 0 < τ) (hs : σ < τ) (ha : τ < a)
    (hr : ∀ᵐ x ∂μ, ∃ W, TangentSplitting d F.toHomeomorph.toEquiv (φ x) W ∧
      ∀ i, finrank ℝ (W i) = m i) :
    ∃ du : ℕ, 0 < du ∧ ∀ᵐ x ∂μ, ∃ L : ImmersedLeaf I(d) N β, L.center = φ x ∧
      L.dim = du ∧ FastLeaf F.toHomeomorph.toEquiv τ (φ x) = range L.param := by
  obtain ⟨du, hu, h⟩ := fastDisk_observation he F hm hφ hg ht hs ha hr
  refine ⟨du, hu, ?_⟩
  filter_upwards [h] with z hz
  obtain ⟨L, hd, hL, _⟩ := hz
  exact ⟨L, hL.center, hd, hL.leaf⟩

private theorem bijOn_of_linearEquiv {U V : Type*}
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
theorem paired_fast_disks {α b : ℝ} (f : C1PlusHolderDiffeo I(k) M α)
    (F : C1PlusHolderDiffeo I(d) N β) (μ : Measure M) [IsProbabilityMeasure μ]
    (he : Ergodic f μ) {proj : N → M} {φ : M → N} {K : ℝ≥0}
    (hproj : LipschitzWith K proj) (hfac : Function.Semiconj proj F f)
    (hm : Measurable φ) (hφ : Function.Semiconj φ f F) (hid : Function.LeftInverse proj φ)
    {mF m : ℝ → ℕ} (hsp : ∀ᵐ x ∂μ, SpectrumAt d k F.toHomeomorph.toEquiv
      f.toHomeomorph.toEquiv proj mF m (φ x))
    (hb : IsGreatest {r | m r < mF r} b) (ha : 0 < m a) (hap : 0 < a) (hba : b < a) :
    ∃ σ τ : ℝ, max 0 b < σ ∧ σ < τ ∧ τ < a ∧ RankGap m σ a ∧ RankGap mF σ a ∧
      ∃ du dv : ℕ, 0 < du ∧ 0 < dv ∧ ∀ᵐ x ∂μ,
        ∃ (L : ImmersedLeaf I(k) M α) (P : ImmersedLeaf I(d) N β),
          L.dim = du ∧ P.dim = dv ∧ FastDisk I(k) f.toHomeomorph.toEquiv τ x L ∧
          FastDisk I(d) F.toHomeomorph.toEquiv τ (φ x) P ∧
          MapsTo proj (range P.param) (range L.param) ∧
          BijOn (mfderiv I(d) I(k) proj (φ x))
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
  let T := f.toHomeomorph.toMeasurableEquiv
  have hT : Ergodic T μ := he
  obtain ⟨du, hu, hL⟩ := fastDisk_observation hT f (φ := id) measurable_id
    (fun _ => rfl) hgap ht hst hta (by
      filter_upwards [hsp] with x hx
      obtain ⟨_, V, _, hV, hdim, _⟩ := hx
      have hh : ∃ W, TangentSplitting k f.toHomeomorph.toEquiv (proj (φ x)) W ∧
          ∀ i, finrank ℝ (W i) = m i := ⟨V, hV, fun i => (hdim i).2⟩
      rw [hid x] at hh
      exact hh)
  obtain ⟨dv, hv, hP⟩ := fastDisk_observation hT F hm hφ hup ht hst hta (by
    filter_upwards [hsp] with x hx
    obtain ⟨U, _, hU, _, hdim, _⟩ := hx
    exact ⟨U, hU, fun i => (hdim i).1⟩)
  refine ⟨s, t, hs, hst, hta, hgap, hup, du, dv, hu, hv, ?_⟩
  filter_upwards [hL, hP, hsp] with x hx hz hspec
  obtain ⟨L, hL₁, hL₂, hL₃⟩ := hx
  obtain ⟨P, hP₁, hP₂, hP₃⟩ := hz
  refine ⟨L, P, hL₁, hP₁, hL₂, hP₂, ?_, ?_⟩
  · have hh := FastLeaves.mapsTo_of_semiconj (T := F.toHomeomorph.toEquiv)
      (S := f.toHomeomorph.toEquiv) (τ := t) (x := φ x) hfac hproj
    rw [← hP₂.leaf, ← hL₂.leaf, fastLeaf_eq, fastLeaf_eq]
    rw [hid x] at hh
    exact hh
  · obtain ⟨U, V, hU, hV, hdim, _, _, hvert, hbij⟩ := hspec
    obtain ⟨e, he⟩ := hbij a (by
      rw [hvert]
      exact fun _ hr => (hb.2 hr).trans_lt hba)
    have hL₄ : range (mfderiv I(L.dim) I(k) L.param 0) = SetLike.coe (band V (Ici a)) := by
      have hh := hL₃
      change ∀ W, TangentSplitting k f.toHomeomorph.toEquiv x W →
        (∀ i, finrank ℝ (W i) = m i) →
        range (mfderiv I(L.dim) I(k) L.param 0) = SetLike.coe (band W (Ici a)) at hh
      rw [← hid x] at hh
      exact hh V hV fun i => (hdim i).2
    erw [hL₄, hP₃ U hU (fun i => (hdim i).1)]
    exact bijOn_of_linearEquiv (q := mfderiv I(d) I(k) proj (φ x)) e he

set_option maxHeartbeats 1300000 in
/-- Geometric input for Theorem A. The multiplicities can be taken from
Frame.spectrum. Only measurability and equivariance of the section are used.
The projection conclusion is inclusion of ranges. -/
theorem paired_fast_leaves {α b : ℝ} (f : C1PlusHolderDiffeo I(k) M α)
    (F : C1PlusHolderDiffeo I(d) N β) (μ : Measure M) [IsProbabilityMeasure μ]
    (he : Ergodic f μ) {proj : N → M} {φ : M → N} {K : ℝ≥0}
    (hproj : LipschitzWith K proj) (hfac : Function.Semiconj proj F f)
    (hm : Measurable φ) (hφ : Function.Semiconj φ f F) (hid : Function.LeftInverse proj φ)
    {mF m : ℝ → ℕ} (hsp : ∀ᵐ x ∂μ, SpectrumAt d k F.toHomeomorph.toEquiv
      f.toHomeomorph.toEquiv proj mF m (φ x))
    (hb : IsGreatest {r | m r < mF r} b) (ha : 0 < m a) (hap : 0 < a) (hba : b < a) :
    ∃ τ : ℝ, max 0 b < τ ∧ τ < a ∧ RankGap m τ a ∧ RankGap mF τ a ∧
      ∃ du dv : ℕ, 0 < du ∧ 0 < dv ∧ ∀ᵐ x ∂μ,
        ∃ (L : ImmersedLeaf I(k) M α) (P : ImmersedLeaf I(d) N β),
          L.center = x ∧ P.center = φ x ∧ L.dim = du ∧ P.dim = dv ∧
          FastLeaf f.toHomeomorph.toEquiv τ x = range L.param ∧
          FastLeaf F.toHomeomorph.toEquiv τ (φ x) = range P.param ∧
          MapsTo proj (range P.param) (range L.param) := by
  obtain ⟨s, t, hs, hst, hta, hg, hg', du, dv, hu, hv, h⟩ :=
    paired_fast_disks f F μ he hproj hfac hm hφ hid hsp hb ha hap hba
  refine ⟨t, hs.trans hst, hta, ⟨hta, ha, fun c hc => hg.2.2 c (hst.trans hc)⟩,
    ⟨hta, hg'.2.1, fun c hc => hg'.2.2 c (hst.trans hc)⟩, du, dv, hu, hv, ?_⟩
  filter_upwards [h] with x hx
  obtain ⟨L, P, hd, hd', hl, hp, hmap, _⟩ := hx
  exact ⟨L, P, hl.center, hp.center, hd, hd', hl.leaf, hp.leaf, hmap⟩

end InvariantGraphs
