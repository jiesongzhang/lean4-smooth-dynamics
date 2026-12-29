import PesinBridge.CGeometry

/-!
# Selection of the oscillation rate on a fast disk

The auxiliary cut may avoid the entire ambient spectrum, even when the
endpoint under consideration is a base exponent. To rule out the endpoint
it suffices to improve across a vertical gap using two regular cuts.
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

/-- Select a critical vertical rate from uniform contraction on disks.
The improvement hypothesis only involves cuts outside the full spectrum S. -/
theorem select_vertical_rate {S V : Set ℝ} {G : ℝ → Prop} {τ : ℝ}
    (hf : S.Finite) (hv : V ⊆ S) (ht : 0 < τ) (hnt : τ ∉ S)
    (hmono : ∀ s t, s ≤ t → G t → G s)
    (hstop : ¬ G τ)
    (hup : ∀ l s t, 0 < l → l < s → s < t → t ≤ τ → l ∉ S → t ∉ S →
      Disjoint (Ioc l t) V → G s → G t) :
    ∃ γ : ℝ, 0 ≤ γ ∧ γ < τ ∧ (γ = 0 ∨ γ ∈ V) ∧
      (∀ s, 0 < s → s < γ → G s) ∧ (∀ t, γ < t → ¬ G t) := by
  let E := insert (0 : ℝ) {s | 0 < s ∧ G s}
  have h0 : 0 ∈ E := mem_insert _ _
  have hbound : τ ∈ upperBounds E := by
    rintro s (rfl | ⟨_,hs⟩)
    · exact ht.le
    · exact le_of_not_ge fun h => hstop (hmono τ s h hs)
  let γ := sSup E
  have hs : IsLUB E γ := isLUB_csSup ⟨0,h0⟩ ⟨τ,hbound⟩
  have hpos := hs.1 h0
  have hle := hs.2 hbound
  have left : ∀ s, 0 < s → s < γ → G s := by
    intro s hs' hsg
    obtain ⟨r, hr, hsr⟩ := hs.exists_between hsg
    rcases hr with rfl | ⟨_,hg⟩
    · exact (hs'.not_ge hsr.1.le).elim
    · exact hmono s r hsr.1.le hg
  have right : ∀ t, γ < t → ¬ G t :=
    fun t ht' hg => ht'.not_ge (hs.1 (Or.inr ⟨hpos.trans_lt ht', hg⟩))
  have hva : γ = 0 ∨ γ ∈ V := by
    rcases hpos.eq_or_lt with h | h
    · exact Or.inl h.symm
    right
    by_contra hn
    have hh : (S \ {γ})ᶜ ∈ 𝓝 γ :=
      (hf.sdiff (t := {γ})).isClosed.isOpen_compl.mem_nhds (by simp)
    obtain ⟨u,v,⟨hu,hv'⟩,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hh
    obtain ⟨l,hl,hlg⟩ := exists_between (max_lt h hu)
    obtain ⟨s,hls,hsg⟩ := exists_between hlg
    obtain ⟨t,hgt,htv,htt,hnt',hopt⟩ : ∃ t, γ ≤ t ∧ t < v ∧ t ≤ τ ∧ t ∉ S ∧ (γ < t ∨ t = τ) := by
      rcases hle.eq_or_lt with he | hlt
      · exact ⟨τ,hle,he ▸ hv',le_rfl,hnt,Or.inr rfl⟩
      obtain ⟨t,hgt,ht⟩ := exists_between (lt_min hv' hlt)
      obtain ⟨htv,htt⟩ := lt_min_iff.mp ht
      exact ⟨t,hgt.le,htv,htt.le,(fun hmem =>
        hsub ⟨hu.trans hgt,htv⟩ ⟨hmem,hgt.ne'⟩),Or.inl hgt⟩
    obtain ⟨hl₀,hul⟩ := max_lt_iff.mp hl
    have hnl : l ∉ S := fun hmem =>
      hsub ⟨hul,hlg.trans hv'⟩ ⟨hmem,hlg.ne⟩
    have hd : Disjoint (Ioc l t) V := by
      refine disjoint_left.mpr fun i hi hiv => ?_
      exact hsub ⟨hul.trans hi.1, hi.2.trans_lt htv⟩
        ⟨hv hiv, fun he => hn ((mem_singleton_iff.mp he) ▸ hiv)⟩
    have hgg := hup l s t hl₀ hls (hsg.trans_le hgt) htt hnl hnt' hd
      (left s (hl₀.trans hls) hsg)
    exact hopt.elim (fun h => right t h hgg) (fun h => hstop (h ▸ hgg))
  have hlt : γ < τ := lt_of_le_of_ne hle fun he =>
    hva.elim (fun h => ht.ne (h.symm.trans he)) (fun h => hnt (he ▸ hv h))
  exact ⟨γ,hpos,hlt,hva,left,right⟩

variable {M N : Type} [MetricSpace M] [MetricSpace N] {f : M ≃ M} {F : N ≃ N}
    {τ s t l : ℝ} {φ : M → N} {proj : N → M}

def DiskRate (f : M ≃ M) (F : N ≃ N) (φ : M → N) (τ s : ℝ) (x : M) : Prop :=
  ∃ r > (0 : ℝ), ∃ R > (0 : ℝ), MapsTo φ (Tube f τ r x) (Tube F s R (φ x))

theorem DiskRate.mono {x : M} (h : DiskRate f F φ τ t x) (hst : s ≤ t) :
    DiskRate f F φ τ s x := by
  obtain ⟨r,hr,R,hR,hm⟩ := h
  exact ⟨r,hr,R,hR,fun _ hy => tube_of_faster hst hR.le (hm hy)⟩

/-- Loss of an arbitrarily small amount of exponential decay makes
the entire target tube as small as desired. -/
theorem DiskRate.shrink {x : M} (h : DiskRate f F φ τ s x) (hls : l < s)
    (hm : Continuous φ) (hf : Continuous F.symm) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r > (0 : ℝ), MapsTo φ (Tube f τ r x) (Tube F l δ (φ x)) := by
  obtain ⟨r,hr,R,hR,hmap⟩ := h
  obtain ⟨n, hn⟩ := eventually_atTop.mp ((Real.tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hls))).eventually
      (eventually_ge_atTop (R / δ)))
  have hshort : ∀ᶠ y in 𝓝 x, ∀ i : Fin n,
      dist (F.symm^[i.val] (φ x)) (F.symm^[i.val] (φ y)) < δ * Real.exp (-l * i.val) := by
    refine eventually_all.mpr fun i => ?_
    exact (continuousAt_const.dist (((hf.iterate i.val).comp hm).continuousAt)).eventually_lt_const
      (by simp [Function.comp_apply, mul_pos hδ (Real.exp_pos _)])
  obtain ⟨ρ,hρ,hρ'⟩ := Metric.eventually_nhds_iff.mp hshort
  refine ⟨min r (ρ/2), by positivity, fun y hy i => ?_⟩
  by_cases hi : i < n
  · have hd : dist x y ≤ min r (ρ/2) := by simpa using hy 0
    exact (hρ' (y := y) (by rw [dist_comm]; exact
      (hd.trans (min_le_right _ _)).trans_lt (half_lt_self hρ)) ⟨i,hi⟩).le
  have h' : R / δ ≤ Real.exp ((s-l) * i) := hn i (not_lt.mp hi)
  refine (hmap (tube_mono (min_le_left _ _) hy) i).trans ?_
  calc
    _ ≤ δ * Real.exp ((s-l) * i) * Real.exp (-s * i) :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀' hδ).mp h') (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; ring_nf

theorem DiskRate.improve {x : M} (h : DiskRate f F φ τ s x) (hls : l < s)
    (hm : Continuous φ) (hf : Continuous F.symm) (hid : Function.LeftInverse proj φ)
    (ht : t ≤ τ)
    (hpb : ∃ δ > (0 : ℝ), ∀ y ∈ Tube F l δ (φ x), proj y ∈ Tube f t δ x →
      y ∈ Tube F t 1 (φ x)) : DiskRate f F φ τ t x := by
  obtain ⟨δ,hδ,p⟩ := hpb
  obtain ⟨r,hr,hg⟩ := h.shrink hls hm hf hδ
  refine ⟨min r δ, lt_min hr hδ,1,one_pos, fun y hy =>
    p _ (hg (tube_mono (min_le_left _ _) hy)) ?_⟩
  rw [hid y]
  exact tube_of_faster ht hδ.le (tube_mono (min_le_right _ _) hy)

end InvariantGraphs
