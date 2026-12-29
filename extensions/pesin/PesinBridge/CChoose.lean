import PesinBridge.CSelect
import PesinBridge.TheoremA

/-!
# A critical rate determined by the vertical spectrum

Select one exponent for almost all disks, with no measurable choice of
embedded plaques. Full decay at the base cut would force saturation.
-/
open MeasureTheory
open Filter Topology Set Bundle Manifold Module
open scoped ContDiff Manifold NNReal
open SmoothDynamics SmoothDynamics.Pesin SmoothDynamics.Frame SmoothDynamics.QuotientFlags
open RenormalisationCLT.Pesin

namespace InvariantGraphs

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "R(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

variable {d k : ℕ} {N M : Type}
  [MetricSpace N] [ChartedSpace E(d) N] [MetricSpace M] [ChartedSpace E(k) M]
  [IsManifold I(d) ∞ N] [IsManifold I(k) ∞ M]
  [RiemannianBundle R(d,N)] [RiemannianBundle R(k,M)]
  {α β : ℝ} {proj : N → M} {φ : M → N}

variable [MeasurableSpace N] [BorelSpace N] [CompactSpace N] [ConnectedSpace N]
  [IsContMDiffRiemannianBundle I(d) ∞ E(d) R(d,N)] [IsRiemannianManifold I(d) N]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [ConnectedSpace M]
  [IsContMDiffRiemannianBundle I(k) ∞ E(k) R(k,M)] [IsRiemannianManifold I(k) M]

variable {a b τ : ℝ} {du : ℕ}

set_option maxHeartbeats 1600000 in
omit [ConnectedSpace M] [IsContMDiffRiemannianBundle I(k) ∞ E(k) R(k,M)] [IsRiemannianManifold I(k) M] in
private theorem no_full_rate (f : C1PlusHolderDiffeo I(k) M α)
    (F : C1PlusHolderDiffeo I(d) N β) (μ : Measure M) [IsProbabilityMeasure μ]
    (he : Ergodic f μ) (hfac : Function.Semiconj proj F f)
    (hm : Continuous φ) (hφ : Function.Semiconj φ f F)
    (hid : Function.LeftInverse proj φ) {K : ℝ≥0} (hK : LipschitzWith K proj)
    (ht : 0 < τ) (hta : τ < a)
    (hcut : ∀ᵐ x ∂μ, IsLeast (exponentsAt I(d) F (φ x) ∩ Ici τ) a)
    (hpair : ∀ᵐ x ∂μ, RegularFastPair d k α β f.toHomeomorph.toEquiv
      F.toHomeomorph.toEquiv proj φ τ du x)
    (hn : ∀ᵐ x ∂μ, φ '' FastLeaf f.toHomeomorph.toEquiv τ x ≠
      FastLeaf F.toHomeomorph.toEquiv τ (φ x)) :
    ¬ ∀ᵐ x ∂μ, DiskRate f.toHomeomorph.toEquiv F.toHomeomorph.toEquiv φ τ τ x := by
  intro h
  let T := f.toHomeomorph.toEquiv
  let S := F.toHomeomorph.toEquiv
  let : IsProbabilityMeasure (μ.map φ) :=
    (Measure.isProbabilityMeasure_map_iff hm.measurable.aemeasurable).mpr inferInstance
  have hmp : MeasurePreserving φ μ (μ.map φ) := ⟨hm.measurable, rfl⟩
  have he' : Ergodic F (μ.map φ) :=
    hmp.ergodic_of_ergodic_semiconj he F.toHomeomorph.continuous.measurable hφ
  have htube := ae_tube_subset_fastLeaf F (μ.map φ) he' ht hta
    ((hm.measurableEmbedding hid.injective).ae_map_iff.mpr hcut)
  have hi : MapsTo S (range φ) (range φ) := by
    rintro _ ⟨x,rfl⟩
    exact ⟨f x,hφ x⟩
  have hb : Function.Semiconj proj S.symm T.symm :=
    (show Function.Semiconj proj S T from hfac).inverses_right S.apply_symm_apply T.left_inv
  have hbij : ∀ᵐ x ∂μ, BijOn proj (FastLeaf S τ (φ x)) (FastLeaf T τ x) := by
    filter_upwards [hpair] with x hx
    obtain ⟨L,P,_,_,hl,hq,_,_,e,_,heq,_⟩ := hx
    rw [hl.leaf,hq.leaf]
    refine ⟨?_,?_,?_⟩
    · rintro _ ⟨v,rfl⟩
      exact ⟨e v,heq v⟩
    · rintro _ ⟨v,rfl⟩ _ ⟨w,rfl⟩ hvw
      exact congrArg P.param (e.injective (L.injective
        ((heq v).trans (hvw.trans (heq w).symm))))
    · rintro _ ⟨v,rfl⟩
      refine ⟨P.param (e.symm v),mem_range_self _,?_⟩
      rw [← heq,e.apply_symm_apply]
  rcases ae_leaf_or_no_germ (show Ergodic S (μ.map φ) from he')
    F.toHomeomorph.symm.continuous ht.le (isCompact_range hm).isClosed hi with ha | hg
  · obtain ⟨x,hx,hj,hne⟩ := ((ae_of_ae_map hm.measurable.aemeasurable ha).and
      (hbij.and hn)).exists
    exact hne ((image_eq_iff_subset_graph hj hid).mpr hx)
  obtain ⟨x,hg',hsub,hj,r,hr,R,_,hmap⟩ :=
    ((ae_of_ae_map hm.measurable.aemeasurable hg).and
      ((ae_of_ae_map hm.measurable.aemeasurable htube).and (hbij.and h))).exists
  obtain ⟨δ,hδ,hl⟩ := exists_between (div_pos hr (by positivity : (0 : ℝ) < (K : ℝ)+1))
  have hk : (K : ℝ) * δ ≤ r := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < (K : ℝ)+1)).mp hl
    linarith
  apply hg'
  refine ⟨δ,hδ,fun y hy => ⟨proj y,hj.injOn (hsub R (hmap ?_)) (hsub δ hy) (hid _)⟩⟩
  intro i
  conv_lhs => lhs; rw [← hid x]
  rw [← hb.iterate_right, ← hb.iterate_right]
  refine (hK.dist_le_mul _ _).trans ((mul_le_mul_of_nonneg_left (hy i) K.2).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hk (Real.exp_pos _).le

set_option maxHeartbeats 2400000 in
/-- Obtain the actual maximal base exponent and critical vertical exponent,
as well as the good and bad rates used in both radius estimates. -/
theorem critical_disk_rate (f : C1PlusHolderDiffeo I(k) M α)
    (F : C1PlusHolderDiffeo I(d) N β) (μ : Measure M) [IsProbabilityMeasure μ]
    (he : Ergodic f μ) (hp : ContMDiff I(d) I(k) ∞ proj)
    (hs : ∀ z, Function.Surjective (mfderiv I(d) I(k) proj z)) (hd : k < d)
    (hfac : Function.Semiconj proj F f) (hm : Continuous φ)
    (hφ : Function.Semiconj φ f F) (hid : Function.LeftInverse proj φ)
    {K : ℝ≥0} (hK : LipschitzWith K proj)
    (ht : 0 < τ) (hta : τ < a)
    (hbase : ∀ᵐ x ∂μ, IsLeast (exponentsAt I(k) f x ∩ Ici τ) a)
    (hcut : ∀ᵐ x ∂μ, IsLeast (exponentsAt I(d) F (φ x) ∩ Ici τ) a)
    (hpair : ∀ᵐ x ∂μ, RegularFastPair d k α β f.toHomeomorph.toEquiv
      F.toHomeomorph.toEquiv proj φ τ du x)
    (hn : ∀ᵐ x ∂μ, φ '' FastLeaf f.toHomeomorph.toEquiv τ x ≠
      FastLeaf F.toHomeomorph.toEquiv τ (φ x)) :
    ∃ A γ : ℝ, a ≤ A ∧ (∀ᵐ x ∂μ, IsGreatest (exponentsAt I(k) f x) A) ∧
      0 ≤ γ ∧ γ < τ ∧
      (γ = 0 ∨ ∀ᵐ x ∂μ, γ ∈ verticalRates d k F.toHomeomorph.toEquiv proj (φ x)) ∧
      (∀ s, 0 < s → s < γ → ∀ᵐ x ∂μ,
        DiskRate f.toHomeomorph.toEquiv F.toHomeomorph.toEquiv φ τ s x) ∧
      (∀ s, γ < s → ¬ ∀ᵐ x ∂μ,
        DiskRate f.toHomeomorph.toEquiv F.toHomeomorph.toEquiv φ τ s x) := by
  obtain ⟨g, hg, hg'⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(k) ∞ E(k) R(k,M)).exists_contMDiff
  let : IsContinuousRiemannianBundle E(k) R(k,M) := ⟨g, hg.continuous, hg'⟩
  obtain ⟨G, hG, hG'⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(d) ∞ E(d) R(d,N)).exists_contMDiff
  let : IsContinuousRiemannianBundle E(d) R(d,N) := ⟨G, hG.continuous, hG'⟩
  let u := Frame.choose d N
  let l := Frame.choose k M
  let T := f.toHomeomorph.toMeasurableEquiv
  have hT : Ergodic T μ := he
  let S := F.toHomeomorph.toEquiv
  let s := f.toHomeomorph.toEquiv
  have hF : ContMDiff I(d) I(d) 1 S := F.holder.1
  have hFi : ContMDiff I(d) I(d) 1 S.symm := F.holder_symm.1
  have hf : ContMDiff I(k) I(k) 1 s := f.holder.1
  have hfi : ContMDiff I(k) I(k) 1 s.symm := f.holder_symm.1
  have hobs : Function.Semiconj φ T S := hφ
  obtain ⟨mF,m,_,_,hspec⟩ :=
    spectrum_with_frames u l hT hF hFi hf hfi (hp.of_le (by simp)) hs hd hfac hm.measurable hobs
  have hsp := hspec.mono fun _ hx => hx.1
  obtain ⟨n,rates,_,hr⟩ := exists_ae_lyapunov_spectrum f.toDiffeomorph μ he
  change ∀ᵐ x ∂μ, exponentsAt I(k) f x = range rates at hr
  obtain ⟨x, hspx, hu, hl, hb, hc, hrate⟩ := (hsp.and
    ((ae_rank_support u hT hF hFi hm.measurable hobs).and
      ((ae_rank_support l hT hf hfi (φ := id) measurable_id (fun _ => rfl)).and
        (hbase.and (hcut.and hr))))).exists
  have ha' := hb.1.1
  rw [hrate] at ha'
  obtain ⟨A,hA,hmax⟩ := (finite_range rates).exists_maximal ⟨a,ha'⟩
  have htop : IsGreatest (range rates) A :=
    ⟨hA,fun _ hx => le_of_not_gt fun h => h.not_ge (hmax hx h.le)⟩
  obtain ⟨U,V,hU,hV,hD,_⟩ := hspx
  have hma : 0 < m a := by
    rw [← (hD a).2]
    have h' : ∀ W, TangentSplitting k s x W → ∀ i, i ∈ exponentsAt I(k) f x ↔
        0 < finrank ℝ (W i) := hl
    have hax : a ∈ exponentsAt I(k) f x := hb.1.1
    rw [← hid x] at h' hax
    exact (h' V hV a).mp hax
  have hfin : Set.Finite {i | 0 < mF i} := by
    let : FiniteDimensional ℝ (TangentSpace I(d) (φ x)) :=
      (u.e (φ x)).symm.toLinearEquiv.finiteDimensional
    refine (Submodule.finite_ne_bot_of_iSupIndep hU.indep).subset ?_
    intro i hi
    change U i ≠ ⊥
    rw [Ne, ← Submodule.finrank_eq_zero, (hD i).1]
    exact (show 0 < mF i from hi).ne'
  have hnt : ¬ 0 < mF τ := by
    rw [← (hD τ).1, ← hu U hU τ]
    exact fun h => hta.not_ge (hc.2 ⟨h,mem_Ici.mpr le_rfl⟩)
  have hstop := no_full_rate f F μ he hfac hm hφ hid hK ht hta hcut hpair hn
  obtain ⟨γ,hγ,hγt,hv,hgood,hbad⟩ :=
    select_vertical_rate (G := fun q => ∀ᵐ x ∂μ, DiskRate s S φ τ q x) (V := {i | m i < mF i}) hfin
      (fun _ hi => Nat.zero_lt_of_lt hi) ht hnt
      (fun _ _ h g => g.mono fun _ h' => h'.mono h) hstop (by
        intro p q r hp' hpq hqr hrt hnp hnr hgap hq
        have hpb := ae_pullback_fast_tube f F μ he (hp.of_le (by simp)) hfac hm.measurable
          hφ hid hK hsp hfin hma hp' (hpq.trans hqr) (hrt.trans_lt hta)
          (Nat.eq_zero_of_not_pos hnp) (Nat.eq_zero_of_not_pos hnr)
          (fun _ hi hi' => disjoint_left.mp hgap hi hi')
        filter_upwards [hpb,hq] with z hz hq'
        exact hq'.improve hpq hm F.toHomeomorph.symm.continuous hid hrt hz)
  refine ⟨A,γ,htop.2 ha',hr.mono (fun _ h => h.symm ▸ htop),hγ,hγt,?_,hgood,hbad⟩
  exact hv.imp_right fun h => hsp.mono fun _ hx => by
    obtain ⟨_,_,_,_,_,_,_,hver,_⟩ := hx
    rwa [hver]

end InvariantGraphs
