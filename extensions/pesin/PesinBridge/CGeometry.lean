import PesinBridge.CFlag

/-!
# Regular cuts of the ambient spectrum

The multiplicity tables are those of the actual derivative cocycles.
A common cut is allowed on either side of base exponents that have no
vertical component.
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

private theorem rank_cut {m : ℝ → ℕ} {s a : ℝ}
    (hf : Set.Finite {i | 0 < m i}) (hn : m s = 0) (ha : 0 < m a) (hs : s < a) :
    ∃ σ c, RankGap m σ c ∧ σ < s ∧ s < c := by
  obtain ⟨c, hc, hc'⟩ := (hf.inter_of_left (Ioi s)).exists_minimal ⟨a, ha, hs⟩
  obtain ⟨σ, hσ, hσ'⟩ := ((hf.inter_of_left (Iio s)).insert (s-1)).exists_maximal
    ⟨_, mem_insert _ _⟩
  have hl : σ < s := by
    rcases mem_insert_iff.mp hσ with rfl | h
    · linarith
    · exact h.2
  refine ⟨σ,c,⟨hl.trans hc.2,hc.1,fun i hi hm => ?_⟩,hl,hc.2⟩
  have hi' : s < i := by
    rcases lt_trichotomy s i with h | rfl | h
    · exact h
    · exact (hm.ne' hn).elim
    · exact (hi.not_ge (hσ' (mem_insert_of_mem _ ⟨hm,h⟩) hi.le)).elim
  exact le_of_not_gt fun h => h.not_ge (hc' ⟨hm,hi'⟩ h.le)

variable {d k : ℕ} {N M : Type}
  [MetricSpace N] [ChartedSpace E(d) N] [MetricSpace M] [ChartedSpace E(k) M]
  [IsManifold I(d) ∞ N] [IsManifold I(k) ∞ M]
  [RiemannianBundle R(d,N)] [RiemannianBundle R(k,M)]
  {α β : ℝ} {proj : N → M} {φ : M → N}

variable [MeasurableSpace N] [BorelSpace N] [CompactSpace N] [ConnectedSpace N]
  [IsContMDiffRiemannianBundle I(d) ∞ E(d) R(d,N)] [IsRiemannianManifold I(d) N]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [ConnectedSpace M]
  [IsContMDiffRiemannianBundle I(k) ∞ E(k) R(k,M)] [IsRiemannianManifold I(k) M]

variable {a s t : ℝ}

private theorem disk_band {X : Type} [MeasurableSpace X] {T : X ≃ᵐ X}
    {μ : Measure X} [IsProbabilityMeasure μ] (he : Ergodic T μ)
    (F : C1PlusHolderDiffeo I(d) N β) {ψ : X → N} (hm : Measurable ψ)
    (hψ : Function.Semiconj ψ T F) {m : ℝ → ℕ}
    (hfin : Set.Finite {i | 0 < m i}) (hn : m s = 0) (ha : 0 < m a) (hs : 0 < s) (hsa : s < a)
    (hr : ∀ᵐ x ∂μ, ∃ W, TangentSplitting d F.toHomeomorph.toEquiv (ψ x) W ∧
      ∀ i, finrank ℝ (W i) = m i) :
    ∀ᵐ x ∂μ, ∃ L : ImmersedLeaf I(d) N β, FastDisk I(d) F.toHomeomorph.toEquiv s (ψ x) L ∧
      ∀ W, TangentSplitting d F.toHomeomorph.toEquiv (ψ x) W →
        (∀ i, finrank ℝ (W i) = m i) →
        range (mfderiv I(L.dim) I(d) L.param 0) = SetLike.coe (band W (Ioi s)) := by
  obtain ⟨σ,c,hg,hσ,hc⟩ := rank_cut hfin hn ha hsa
  obtain ⟨_,_,h⟩ := fastDisk_observation he F hm hψ hg hs hσ hc hr
  filter_upwards [h] with x hx
  obtain ⟨L,_,hd,hb⟩ := hx
  refine ⟨L,hd,fun W hW hdim => ?_⟩
  rw [hb W hW hdim]
  congr 1
  refine le_antisymm (band_mono W (fun _ hi => hc.trans_le hi)) (iSup₂_le fun i hi => ?_)
  by_cases hpos : 0 < m i
  · exact le_iSup₂ (f := fun j (_ : j ∈ Ici c) => W j) i (hg.2.2 i (hσ.trans hi) hpos)
  · rw [Submodule.finrank_eq_zero.mp ((hdim i).trans (Nat.eq_zero_of_not_pos hpos))]
    exact bot_le

set_option maxHeartbeats 2200000 in
theorem ae_pullback_fast_tube (f : C1PlusHolderDiffeo I(k) M α)
    (F : C1PlusHolderDiffeo I(d) N β) (μ : Measure M) [IsProbabilityMeasure μ]
    (he : Ergodic f μ) (hp : ContMDiff I(d) I(k) 1 proj)
    (hfac : Function.Semiconj proj F f) (hm : Measurable φ)
    (hφ : Function.Semiconj φ f F) (hid : Function.LeftInverse proj φ)
    {K : ℝ≥0} (hK : LipschitzWith K proj)
    {mF m : ℝ → ℕ} (hsp : ∀ᵐ x ∂μ, SpectrumAt d k F.toHomeomorph.toEquiv
      f.toHomeomorph.toEquiv proj mF m (φ x))
    (hfin : Set.Finite {i | 0 < mF i}) (ha : 0 < m a)
    (hs : 0 < s) (hst : s < t) (hta : t < a)
    (hns : mF s = 0) (hnt : mF t = 0)
    (hgap : ∀ i ∈ Ioc s t, ¬ m i < mF i) :
    ∀ᵐ x ∂μ, ∃ δ > (0 : ℝ), ∀ y ∈ Tube F.toHomeomorph.toEquiv s δ (φ x),
      proj y ∈ Tube f.toHomeomorph.toEquiv t δ x →
        y ∈ Tube F.toHomeomorph.toEquiv t 1 (φ x) := by
  have hmul : ∀ i, m i ≤ mF i := by
    obtain ⟨_,_,_,_,_,_,_,hr,_⟩ := hsp.exists
    intro i
    rw [hr i]
    exact Nat.le_add_right _ _
  let T := f.toHomeomorph.toMeasurableEquiv
  have hT : Ergodic T μ := he
  have hU : ∀ᵐ x ∂μ, ∃ W, TangentSplitting d F.toHomeomorph.toEquiv (φ x) W ∧
      ∀ i, finrank ℝ (W i) = mF i := by
    filter_upwards [hsp] with x hx
    obtain ⟨U,_,hu,_,hd,_⟩ := hx
    exact ⟨U,hu,fun i => (hd i).1⟩
  have hL := disk_band hT f (ψ := id) measurable_id (fun _ => rfl)
    (m := m) (hfin.subset (fun i hi => lt_of_lt_of_le hi (hmul i)))
    (Nat.eq_zero_of_le_zero ((hmul t).trans_eq hnt)) ha (hs.trans hst) hta (by
      filter_upwards [hsp] with x hx
      obtain ⟨_,V,_,hv,hd,_⟩ := hx
      have hh : ∃ W, TangentSplitting k f.toHomeomorph.toEquiv (proj (φ x)) W ∧
          ∀ i, finrank ℝ (W i) = m i := ⟨V,hv,fun i => (hd i).2⟩
      rw [hid x] at hh
      exact hh)
  have hP := disk_band hT F hm hφ hfin hns (ha.trans_le (hmul a)) hs (hst.trans hta) hU
  have hQ := disk_band hT F hm hφ hfin hnt (ha.trans_le (hmul a)) (hs.trans hst) hta hU
  filter_upwards [hL,hP,hQ,hsp] with x hx hy hz hw
  obtain ⟨L,hl,hbl⟩ := hx
  obtain ⟨P,hp',hbp⟩ := hy
  obtain ⟨Q,hq,hbq⟩ := hz
  refine pullback_fast_tube hp' hq hl (hid x) hp hfac hK hst.le ?_ one_pos
  obtain ⟨U,V,hu,hv,hd,hm',hr,_⟩ := hw
  change ∀ W, TangentSplitting k f.toHomeomorph.toEquiv x W →
    (∀ i, finrank ℝ (W i) = m i) →
    range (mfderiv I(L.dim) I(k) L.param 0) = SetLike.coe (band W (Ioi t)) at hbl
  rw [← hid x] at hbl
  erw [hbp U hu (fun i => (hd i).1), hbq U hu (fun i => (hd i).1),
    hbl V hv (fun i => (hd i).2)]
  intro v hv' hproj
  refine vertical_gap_band hv.indep hm' hst.le (fun i hi => ?_) hv' hproj
  apply Submodule.finrank_eq_zero.mp
  have hn := hgap i hi
  rw [hr i] at hn
  exact Nat.eq_zero_of_not_pos fun h => hn (Nat.lt_add_of_pos_right h)

end InvariantGraphs
