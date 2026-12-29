import PesinBridge.FastBoxSweep

/-!
# An averaged transverse estimate for fast boxes

It suffices to control the average tube mass at a sequence of scales.
A double counting argument turns a bound for close pairs into absolute
continuity against a reference measure with a lower ball bound.
The good centers can change at every scale.
-/

open Filter MeasureTheory Metric Set Topology
open scoped NNReal ENNReal MeasureTheory

namespace InvariantGraphs

section AveragedBall

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν ρ : Measure X} [IsFiniteMeasure ν] [IsFiniteMeasure ρ]

/-- Count nearby pairs in two orders, recentering each nonempty section
at one of its good points. -/
private theorem nearby_pairs {G V : Set X} (hG : MeasurableSet G) (hV : MeasurableSet V)
    {r a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hsub : ∀ x ∈ G, ball x (r / 2) ⊆ V)
    (hl : ∀ x ∈ G, a ≤ ρ.real (ball x (r / 2)))
    (hu : ∀ x ∈ G, ν (ball x r) ≤ ENNReal.ofReal b) :
    a * ν.real G ≤ b * ρ.real V := by
  let W := {p : X × X | p.1 ∈ G ∧ dist p.2 p.1 < r / 2}
  have hw : MeasurableSet W := (hG.preimage measurable_fst).inter
    (measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const)
  have hlo : ENNReal.ofReal a * ν G ≤ (ν.prod ρ) W := by
    rw [Measure.prod_apply hw, ← setLIntegral_const, ← lintegral_indicator hG]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ G
    · rw [indicator_of_mem hx]
      refine ((ENNReal.ofReal_le_iff_le_toReal (measure_ne_top ρ _)).2 (hl x hx)).trans ?_
      exact measure_mono fun y hy => ⟨hx, hy⟩
    · rw [indicator_of_notMem hx]
      exact zero_le
  have hhi : (ν.prod ρ) W ≤ ENNReal.ofReal b * ρ V := by
    rw [Measure.prod_apply_symm hw, ← setLIntegral_const, ← lintegral_indicator hV]
    refine lintegral_mono fun y => ?_
    let F := (fun x => (x,y)) ⁻¹' W
    change ν F ≤ _
    rcases F.eq_empty_or_nonempty with h | ⟨x, hx⟩
    · rw [h, measure_empty]
      exact zero_le
    have hy : y ∈ V := hsub x hx.1 hx.2
    rw [indicator_of_mem hy]
    refine (measure_mono ?_).trans (hu x hx.1)
    intro z hz
    have hx' : dist y x < r / 2 := hx.2
    have hz' : dist y z < r / 2 := hz.2
    apply mem_ball.mpr
    rw [dist_comm y z] at hz'
    exact (dist_triangle z y x).trans_lt (by linarith)
  have h := ENNReal.toReal_mono (by finiteness) (hlo.trans hhi)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha,
    ENNReal.toReal_ofReal hb] at h

/-- At each scale Markov's inequality retains half the mass of K.
The cutoff is independent of the scale. -/
private theorem good_centers {K : Set X} (hK : MeasurableSet K)
    {r s T C : ℝ} (hs : 0 < s) (hT : 0 < T) (hC : 0 ≤ C)
    (hcut : C ≤ T * (ν.real K / 2))
    (havg : ∫⁻ z, ν (ball z r) ∂ν ≤ ENNReal.ofReal (C * s)) :
    ∃ G ⊆ K, MeasurableSet G ∧ ν.real K / 2 ≤ ν.real G ∧
      ∀ x ∈ G, ν (ball x r) ≤ ENNReal.ofReal (T * s) := by
  have hm : Measurable fun z => ν (ball z r) :=
    measurable_measure_prodMk_left (ν := ν) (s := {p : X × X | dist p.2 p.1 < r})
      (measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const)
  let D := {z | ENNReal.ofReal (T * s) ≤ ν (ball z r)}
  have hD : MeasurableSet D := measurableSet_le measurable_const hm
  have hd : ENNReal.ofReal (T * s) * ν D ≤ ENNReal.ofReal (C * s) :=
    (mul_meas_ge_le_lintegral hm _).trans havg
  have hd' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hd
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_pos hT hs).le,
    ENNReal.toReal_ofReal (mul_nonneg hC hs.le)] at hd'
  have hsmall : ν.real D ≤ ν.real K / 2 := by
    apply le_of_mul_le_mul_left _ hT
    refine le_of_mul_le_mul_right ?_ hs
    rw [mul_right_comm T (ν.real D)]
    exact hd'.trans (mul_le_mul_of_nonneg_right hcut hs.le)
  refine ⟨K \ D, sdiff_subset, hK.diff hD, ?_, fun x hx => le_of_not_ge hx.2⟩
  have hsub : K ⊆ (K \ D) ∪ D := fun x hx => by
    by_cases h : x ∈ D
    · exact Or.inr h
    · exact Or.inl ⟨hx, h⟩
  have h := (measureReal_mono (μ := ν) hsub).trans (measureReal_union_le _ _)
  linarith

/-- A compact set with uniformly positive mass of good centers at
arbitrarily small scales must have positive reference measure. -/
private theorem compact_measure_ne_zero {K : Set X} (hK : IsCompact K)
    {k c r₀ : ℝ} (hc : 0 < c) (hr₀ : 0 < r₀)
    (hvol : ∀ z r, 0 < r → r < r₀ → c * r ^ k ≤ ρ.real (ball z r))
    {β T : ℝ} (hβ : 0 < β) (hT : 0 < T)
    (hh : ∀ δ : ℝ, 0 < δ → ∃ r : ℝ, 0 < r ∧ r < δ ∧
      ∃ G ⊆ K, MeasurableSet G ∧ β ≤ ν.real G ∧
        ∀ x ∈ G, ν (ball x r) ≤ ENNReal.ofReal (T * r ^ k)) :
    ρ K ≠ 0 := by
  intro hzero
  let d := c / (2 : ℝ) ^ k
  have hd : 0 < d := by unfold d; positivity
  let ε := d * β / T
  have hε : 0 < ε := by unfold ε; positivity
  have hsmall : ρ K < ENNReal.ofReal ε := by
    rw [hzero]
    exact ENNReal.ofReal_pos.mpr hε
  obtain ⟨V, hKV, hV, hVε⟩ := K.exists_isOpen_lt_of_lt _ hsmall
  have hV' : ρ.real V < ε := by
    have h := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).2 hVε
    rwa [ENNReal.toReal_ofReal hε.le] at h
  obtain ⟨δ, hδ, hδV⟩ := hK.exists_thickening_subset_open hV hKV
  obtain ⟨r, hrn, hn, G, hGK, hG, hlarge, hgood⟩ := hh _ (lt_min hδ hr₀)
  have hs : 0 < r ^ k := by positivity
  have hneigh : ∀ x ∈ G, ball x (r / 2) ⊆ V := by
    intro x hx
    refine (ball_subset_ball ?_).trans ((ball_subset_thickening (hGK hx) δ).trans hδV)
    exact (half_lt_self hrn).le.trans (lt_min_iff.mp hn).1.le
  have hl : ∀ x ∈ G, d * r ^ k ≤ ρ.real (ball x (r / 2)) := by
    intro x _
    have h := hvol x (r / 2) (half_pos hrn) ((half_lt_self hrn).trans (lt_min_iff.mp hn).2)
    rw [Real.div_rpow hrn.le (by norm_num)] at h
    unfold d
    rwa [div_mul_eq_mul_div, mul_div_assoc]
  have hpair := nearby_pairs hG hV.measurableSet (mul_pos hd hs).le (mul_pos hT hs).le
    hneigh hl hgood
  have hmass : d * ν.real G ≤ T * ρ.real V := by
    apply le_of_mul_le_mul_right _ hs
    rwa [mul_right_comm d, mul_right_comm T]
  have ht := (lt_div_iff₀ hT).mp hV'
  rw [mul_comm _ T] at ht
  exact ht.not_ge ((mul_le_mul_of_nonneg_left hlarge hd.le).trans hmass)

/-- A finite measure with bounded normalized close-pair mass along any
null sequence of positive scales is absolutely continuous with respect to
a reference measure satisfying the matching lower ball bound. -/
theorem ac_of_averaged_ball {k c r₀ : ℝ} (hc : 0 < c) (hr₀ : 0 < r₀)
    (hvol : ∀ z r, 0 < r → r < r₀ → c * r ^ k ≤ ρ.real (ball z r))
    {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (hr0 : Tendsto r atTop (𝓝 0))
    {C : ℝ} (hh : ∀ n, ∫⁻ z, ν (ball z (r n)) ∂ν ≤ ENNReal.ofReal (C * r n ^ k)) :
    ν ≪ ρ := by
  refine Measure.AbsolutelyContinuous.mk fun S hS hρ => ?_
  by_contra hn
  obtain ⟨K, hKS, hK, hpos⟩ := hS.exists_lt_isCompact (pos_of_ne_zero hn)
  have hKp : 0 < ν.real K := ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  let T := (|C| + 1) / (ν.real K / 2)
  have hT : 0 < T := by unfold T; positivity
  have hcut : |C| ≤ T * (ν.real K / 2) := by
    unfold T
    rw [div_mul_cancel₀ _ (by positivity)]
    exact le_add_of_nonneg_right zero_le_one
  refine compact_measure_ne_zero (ν := ν) hK hc hr₀ hvol (half_pos hKp) hT ?_
    (measure_mono_null hKS hρ)
  intro δ hδ
  obtain ⟨n, hn⟩ := (hr0.eventually (eventually_lt_nhds hδ)).exists
  have hs : 0 < r n ^ k := Real.rpow_pos_of_pos (hr n) _
  have hh' := (hh n).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (le_abs_self C) hs.le))
  exact ⟨r n, hr n, hn, good_centers hK.measurableSet hs hT (abs_nonneg C) hcut hh'⟩

/-- Only a positive fraction of good centers is needed for overlap.
The exceptional centers may depend on the scale. -/
theorem overlap_of_positive_scales {k c r₀ : ℝ} (hc : 0 < c) (hr₀ : 0 < r₀)
    (hvol : ∀ z r, 0 < r → r < r₀ → c * r ^ k ≤ ρ.real (ball z r))
    {β C : ℝ} (hβ : 0 < β)
    (hp : ∀ δ : ℝ, 0 < δ → ∃ r : ℝ, 0 < r ∧ r < δ ∧
      β ≤ ν.real {x | ν.real (ball x r) ≤ C * r ^ k}) :
    ¬ ν ⟂ₘ ρ := by
  rintro ⟨S, hS, hν, hρ⟩
  have hβ' := half_pos hβ
  obtain ⟨K, hKS, hK, hsmall⟩ := hS.compl.exists_isCompact_sdiff_lt
    (measure_ne_top ν _) (ENNReal.ofReal_pos.mpr hβ').ne'
  have hloss : ν.real Kᶜ < β / 2 := by
    have hsub : Kᶜ ⊆ S ∪ (Sᶜ \ K) := by
      intro x hx
      by_cases hs : x ∈ S
      · exact Or.inl hs
      · exact Or.inr ⟨hs, hx⟩
    have h := (measure_mono (μ := ν) hsub).trans (measure_union_le _ _)
    rw [hν, zero_add] at h
    have hl := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).2
      (h.trans_lt hsmall)
    rwa [ENNReal.toReal_ofReal hβ'.le] at hl
  refine compact_measure_ne_zero (ν := ν) hK hc hr₀ hvol hβ'
    (show 0 < |C| + 1 by positivity) ?_ (measure_mono_null hKS hρ)
  intro δ hδ
  obtain ⟨r, hr, hδr, hmass⟩ := hp δ hδ
  let D := {x | ν.real (ball x r) ≤ C * r ^ k}
  have hm : Measurable fun z => ν (ball z r) :=
    measurable_measure_prodMk_left (ν := ν) (s := {p : X × X | dist p.2 p.1 < r})
      (measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const)
  have hD : MeasurableSet D := measurableSet_le hm.ennreal_toReal measurable_const
  refine ⟨r, hr, hδr, K ∩ D, inter_subset_left, hK.measurableSet.inter hD, ?_, ?_⟩
  · have hsub : D ⊆ (K ∩ D) ∪ Kᶜ := by
      intro x hx
      by_cases hk : x ∈ K
      · exact Or.inl ⟨hk, hx⟩
      · exact Or.inr hk
    have hmass' := hmass.trans ((measureReal_mono hsub).trans (measureReal_union_le _ _))
    linarith
  · intro x hx
    have h : ν.real (ball x r) ≤ (|C| + 1) * r ^ k := hx.2.trans
      (mul_le_mul_of_nonneg_right ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one))
        (Real.rpow_nonneg hr.le _))
    have h' := ENNReal.ofReal_le_ofReal h
    rwa [ofReal_measureReal] at h'

end AveragedBall

namespace FastBox

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} {f : X ≃ X} {t : ℝ} {k du : ℕ}
    (b : FastBox μ f t k du)

/-- The plaque map, extended by the center off the compact product. -/
noncomputable def sweepMap : X × E(du) → X := by
  classical
  exact (b.A ×ˢ b.B).piecewise b.q Prod.fst

omit [BorelSpace X] in
theorem sweepMap_eqOn : EqOn b.sweepMap b.q (b.A ×ˢ b.B) := by
  classical
  exact (b.A ×ˢ b.B).piecewise_eqOn _ _

/-- Sweep the center law across the common window. -/
noncomputable def sweep : Measure X :=
  ((μ.restrict b.A).prod
    ((μH[Module.finrank ℝ E(du)] : Measure E(du)).restrict b.B)).map b.sweepMap

omit [BorelSpace X] in
instance [IsFiniteMeasure μ] : IsFiniteMeasure b.sweep := by
  let : IsFiniteMeasure ((μH[Module.finrank ℝ E(du)] : Measure E(du)).restrict b.B) :=
    isFiniteMeasure_restrict.mpr b.compactB.measure_lt_top.ne
  unfold sweep
  infer_instance

variable [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
theorem measurable_sweepMap : Measurable b.sweepMap := by
  classical
  exact b.cont.measurable_piecewise continuous_fst.continuousOn
    (b.compactA.measurableSet.prod b.compactB.measurableSet)

/-- A ball mass under the sweep is at most the transverse count
times a fixed multiple of the corresponding parameter volume. -/
theorem sweep_ball_le : ∃ J : ℝ, 0 ≤ J ∧ ∀ z r, 0 < r →
    b.sweep.real (ball z r) ≤
      μ.real {x | x ∈ b.A ∧ ∃ y ∈ Tube f t b.R x, dist y z < r} * (J * r ^ (du : ℝ)) := by
  let ν := (μH[Module.finrank ℝ E(du)] : Measure E(du)).restrict b.B
  let : IsFiniteMeasure ν :=
    isFiniteMeasure_restrict.mpr b.compactB.measure_lt_top.ne
  have hν : ∀ᵐ u ∂ν, u ∈ b.B := ae_restrict_mem b.compactB.measurableSet
  obtain ⟨K, hπ⟩ := b.lip_π
  obtain ⟨C₁, hv⟩ := exists_restrict_ball_bound b.B
  have hv' : ∀ z r, 0 < r → ν.real (ball z r) ≤ C₁ * r ^ (du : ℝ) := by
    intro z r hr
    simpa only [ν, finrank_euclideanSpace_fin] using hv z r hr
  have hmap : ∀ x ∈ b.A, ∀ u ∈ b.B, b.sweepMap (x,u) ∈ b.D ∩ Tube f t b.R x ∧
      b.π (b.sweepMap (x,u)) = u := by
    intro x hx u hu
    rw [b.sweepMap_eqOn (show (x,u) ∈ b.A ×ˢ b.B from ⟨hx, hu⟩)]
    exact b.maps x hx u hu
  let L : ℝ := 2 * K + 1
  have hL : 0 < L := by unfold L; positivity
  refine ⟨|C₁| * L ^ (du : ℝ), by positivity, fun z r hr => ?_⟩
  have hb := tube_slicing_ball (μ := μ) hπ b.measurable_sweepMap hν hmap hv' z _ hr
  rw [Real.mul_rpow hL.le hr.le, ← mul_assoc |C₁|] at hb
  exact hb

private theorem scale_product {r : ℝ} (hr : 0 < r) (C J : ℝ) :
    C * r ^ ((k : ℝ) - (du : ℝ)) * (J * r ^ (du : ℝ)) = C * J * r ^ (k : ℝ) := by
  have hpow : r ^ ((k : ℝ) - (du : ℝ)) * r ^ (du : ℝ) = r ^ (k : ℝ) := by
    rw [← Real.rpow_add hr, sub_add_cancel]
  rw [← hpow]
  ring

/-- The transverse count, averaged over the swept law, controls the
mass of close pairs in that law. -/
theorem sweep_averaged_ball {r : ℕ → ℝ} (hr : ∀ n, 0 < r n)
    {C : ℝ} (hh : ∀ n, ∫⁻ z, μ {x | x ∈ b.A ∧ ∃ y ∈ Tube f t b.R x, dist y z < r n}
      ∂b.sweep ≤ ENNReal.ofReal (C * r n ^ ((k : ℝ) - (du : ℝ)))) :
    ∃ C' : ℝ, ∀ n, ∫⁻ z, b.sweep (ball z (r n)) ∂b.sweep ≤
      ENNReal.ofReal (C' * r n ^ (k : ℝ)) := by
  obtain ⟨J, hJ, hbound⟩ := b.sweep_ball_le
  refine ⟨C * J, fun n => ?_⟩
  let F := fun z => {x | x ∈ b.A ∧ ∃ y ∈ Tube f t b.R x, dist y z < r n}
  let a := J * r n ^ (du : ℝ)
  have hrn := hr n
  have ha : 0 ≤ a := by unfold a; positivity
  calc
    _ ≤ ∫⁻ z, μ (F z) * ENNReal.ofReal a ∂b.sweep := by
      refine lintegral_mono fun z => ?_
      have hb : b.sweep.real (ball z (r n)) ≤ μ.real (F z) * a :=
        hbound z _ hrn
      have h := ENNReal.ofReal_le_ofReal hb
      rwa [ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal,
        ofReal_measureReal] at h
    _ ≤ ENNReal.ofReal (C * r n ^ ((k : ℝ) - (du : ℝ))) * ENNReal.ofReal a := by
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_left (hh n) _
    _ = _ := by
      rw [← ENNReal.ofReal_mul' ha]
      congr 1
      exact scale_product (k := k) (du := du) hrn C J

variable [CompactSpace X]

/-- No uniform control in the ball center or in the scale is required.
The transverse estimate is averaged over the sweep and only tested along
a sequence of shrinking radii. -/
theorem fastFubini_of_averaged_tube (he : Ergodic f μ) (hi : Measurable f.symm)
    {L : ℝ≥0} (hl : LipschitzWith L f)
    {ρ : Measure X} [IsFiniteMeasure ρ] (hρ : ρ ≪ μ)
    {c : ℝ} (hc : 0 < c) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hvol : ∀ z r, 0 < r → r < r₀ → c * r ^ (k : ℝ) ≤ ρ.real (ball z r))
    {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (hr0 : Tendsto r atTop (𝓝 0))
    {C : ℝ} (hh : ∀ n, ∫⁻ z, μ {x | x ∈ b.A ∧ ∃ y ∈ Tube f t b.R x, dist y z < r n}
      ∂b.sweep ≤ ENNReal.ofReal (C * r n ^ ((k : ℝ) - (du : ℝ)))) :
    FastFubini μ f t du := by
  obtain ⟨_, hb⟩ := b.sweep_averaged_ball hr hh
  have hac : b.sweep ≪ μ := (ac_of_averaged_ball hc hr₀ hvol hr hr0 hb).trans hρ
  apply (b.fastFubini_sweep b.measurable_sweepMap b.sweepMap_eqOn).of_overlap he hi hl
  rintro ⟨S, _, hS, hSc⟩
  have hz := measure_union_null hS (hac hSc)
  rw [union_compl_self] at hz
  exact (b.sweep_pos b.measurable_sweepMap).ne' hz

/-- At arbitrarily small scales a fixed positive mass of ball centers
satisfies the transverse bound. The good set may change with the scale.
We only use its outer measure. -/
def PositiveScales : Prop :=
  ∃ β C : ℝ, 0 < β ∧ ∀ δ : ℝ, 0 < δ → ∃ r : ℝ, 0 < r ∧ r < δ ∧
    β ≤ b.sweep.real {z |
      μ.real {x | x ∈ b.A ∧ ∃ y ∈ Tube f t b.R x, dist y z < r} ≤
        C * r ^ ((k : ℝ) - (du : ℝ))}

/-- Overlap with ambient volume suffices for ergodic transfer.
No estimates on the remaining centers are needed. -/
theorem fastFubini_of_positive_scales (he : Ergodic f μ) (hi : Measurable f.symm)
    {L : ℝ≥0} (hl : LipschitzWith L f)
    {ρ : Measure X} [IsFiniteMeasure ρ] (hρ : ρ ≪ μ)
    {c : ℝ} (hc : 0 < c) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hvol : ∀ z r, 0 < r → r < r₀ → c * r ^ (k : ℝ) ≤ ρ.real (ball z r))
    (hp : b.PositiveScales) :
    FastFubini μ f t du := by
  obtain ⟨β, C, hβ, hp⟩ := hp
  obtain ⟨J, hJ, hbound⟩ := b.sweep_ball_le
  apply (b.fastFubini_sweep b.measurable_sweepMap b.sweepMap_eqOn).of_overlap he hi hl
  rintro ⟨S, hS, hν, hSc⟩
  refine overlap_of_positive_scales (ν := b.sweep) hc hr₀ hvol hβ (C := C * J) ?_
    ⟨S, hS, hν, hρ hSc⟩
  intro δ hδ
  obtain ⟨r, hr, hδr, hmass⟩ := hp δ hδ
  refine ⟨r, hr, hδr, hmass.trans (measureReal_mono ?_)⟩
  intro z hz
  change b.sweep.real (ball z r) ≤ _
  rw [← scale_product (du := du) hr]
  exact (hbound z r hr).trans (mul_le_mul_of_nonneg_right hz
    (mul_nonneg hJ (Real.rpow_nonneg hr.le _)))

end FastBox

end InvariantGraphs
