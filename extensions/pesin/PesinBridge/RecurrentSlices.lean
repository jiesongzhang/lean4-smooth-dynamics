import PesinBridge.BoxTransfer
import PesinBridge.FrequentMass

/-!
# Fixed transverse slices with recurrent mass

Uniform recurrence in a compact center set survives passage to product
volume by the null-set test. Summability would otherwise force almost
every point to miss all late returns in a subsequence. Disintegration of
the product volume then fixes transverse slices before selecting times.
-/

open Filter Topology MeasureTheory Set
open scoped MeasureTheory ENNReal

namespace InvariantGraphs

/-- A qualitative null test suffices to transfer a frequent positive
lower bound for the masses of a sequence of sets. -/
theorem positive_frequent_image_mass {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Y} {D : Set X}
    {s : ℕ → Set X} {f : X → Y}
    (hm : ∀ n, MeasurableSet (s n)) (hs : ∀ n, s n ⊆ D)
    (hf : ∀ n, ν (f '' s n) ≠ ∞)
    (hnull : ∀ Z ⊆ D, ν (f '' Z) = 0 → μ Z = 0)
    {c : ℝ} (hc : 0 < c) (h : ∃ᶠ n : ℕ in atTop, c ≤ μ.real (s n)) :
    ∃ d : ℝ, 0 < d ∧ ∃ᶠ n : ℕ in atTop, d ≤ ν.real (f '' s n) := by
  by_contra he
  have hchoose (j : ℕ) : ∃ n : ℕ, c ≤ μ.real (s n) ∧ ν (f '' s n) ≤ (2⁻¹ : ℝ≥0∞) ^ j := by
    have hsmall : ¬ ∃ᶠ n : ℕ in atTop, (2⁻¹ : ℝ)^j ≤ ν.real (f '' s n) :=
      fun hh => he ⟨_, by positivity, hh⟩
    obtain ⟨n, hn, hn'⟩ := (h.and_eventually (not_frequently.mp hsmall)).exists
    have hu := (ENNReal.lt_ofReal_iff_toReal_lt (hf n)).mpr (not_le.mp hn')
    rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2⁻¹), ENNReal.ofReal_inv_of_pos
      (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat] at hu
    exact ⟨n, hn, hu.le⟩
  choose n hn hn' using hchoose
  have hsum : ∑' j, ν (f '' s (n j)) ≠ ∞ :=
    ne_top_of_le_ne_top (by rw [ENNReal.tsum_geometric_two]; norm_num)
      (tsum_le_tsum (f := fun j => ν (f '' s (n j)))
        (g := fun j => (2⁻¹ : ℝ≥0∞) ^ j) hn')
  have hmiss : ∀ᵐ x ∂μ, ∀ᶠ j in atTop, x ∉ s (n j) := by
    have hy := ae_eventually_notMem (μ := ν) (s := fun j => f '' s (n j)) hsum
    rw [ae_iff] at hy ⊢
    apply hnull
    · intro x hx
      by_contra hxd
      exact hx (Eventually.of_forall fun j hxj => hxd (hs _ hxj))
    · refine measure_mono_null ?_ hy
      rintro _ ⟨x, hx, rfl⟩ hh
      exact hx (hh.mono fun j hj hxj => hj (mem_image_of_mem f hxj))
  let F (j : ℕ) := (s (n j)).indicator (1 : X → ℝ)
  have hlim : Tendsto (fun j => ∫ x, F j x ∂μ) atTop (𝓝 (∫ _ : X, (0 : ℝ) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (F := F) (fun _ => (1 : ℝ))
      (fun j => ((integrable_const _).indicator (hm (n j))).aestronglyMeasurable)
      (integrable_const _)
    · exact fun j => ae_of_all _ fun x => by
        by_cases hx : x ∈ s (n j)
        · change ‖(s (n j)).indicator (1 : X → ℝ) x‖ ≤ 1
          rw [indicator_of_mem hx, Pi.one_apply, norm_one]
        · change ‖(s (n j)).indicator (1 : X → ℝ) x‖ ≤ 1
          rw [indicator_of_notMem hx, norm_zero]; exact zero_le_one
    · filter_upwards [hmiss] with x hx
      exact tendsto_const_nhds.congr' (hx.mono fun j hj => (indicator_of_notMem hj _).symm)
  rw [integral_zero] at hlim
  obtain ⟨j, hj⟩ := (hlim.eventually_lt_const hc).exists
  exact (not_lt_of_ge (hn j)) ((integral_indicator_one (μ := μ) (hm (n j))).symm.trans_lt hj)

/-- Positive product volume at arbitrarily large times produces a fixed
set of slices with infinitely recurring positive section volume. -/
theorem positive_frequent_slices {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    {ν : Measure U} {κ : Measure V} [IsFiniteMeasure ν] [IsFiniteMeasure κ]
    {s : ℕ → Set (U × V)} (hm : ∀ n, MeasurableSet (s n))
    {c : ℝ} (hc : 0 < c) (h : ∃ᶠ n : ℕ in atTop, c ≤ (ν.prod κ).real (s n)) :
    ∃ d : ℝ, 0 < d ∧ 0 < ν {u | ∃ᶠ n : ℕ in atTop, d ≤ κ.real (Prod.mk u ⁻¹' s n)} := by
  let K := κ.real univ + 1
  have hK : 0 < K := add_pos_of_nonneg_of_pos measureReal_nonneg one_pos
  let g (n : ℕ) (u : U) := κ.real (Prod.mk u ⁻¹' s n) / K
  have hg (n : ℕ) : Measurable (g n) :=
    (measurable_measure_prodMk_left (ν := κ) (hm n)).ennreal_toReal.div_const _
  have hpos (n : ℕ) (u : U) : 0 ≤ g n u := div_nonneg measureReal_nonneg hK.le
  have hle (n : ℕ) (u : U) : g n u ≤ 1 :=
    (div_le_one hK).mpr ((measureReal_mono (subset_univ _)).trans
      (le_add_of_nonneg_right zero_le_one))
  have havg : ∃ᶠ n : ℕ in atTop, c / K ≤ ∫ u, g n u ∂ν := by
    refine h.mono fun n hn => ?_
    unfold g
    rw [integral_div]
    simp only [Measure.real_def]
    rw [integral_toReal
      (measurable_measure_prodMk_left (ν := κ) (hm n)).aemeasurable
      (ae_of_all _ (fun _ => measure_lt_top κ _)), ← Measure.prod_apply (hm n)]
    exact div_le_div_of_nonneg_right hn hK.le
  obtain ⟨d, hd, hmore⟩ := positive_frequent_mass hg hpos hle (div_pos hc hK) havg
  refine ⟨d * K, mul_pos hd hK, hmore.trans_le (measure_mono ?_)⟩
  intro u hu
  exact hu.mono (fun n hn => (le_div_iff₀ hK).mp hn)

namespace FastBox

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X ≃ X} {t : ℝ} {k du : ℕ}

/-- On a positive measure family of fixed transverse levels, a uniformly
positive transverse volume of centers returns to the chosen compact block
at arbitrarily large times. The times may depend on the level. -/
theorem recurrent_slices (b : FastBox μ f t k du) {T : X → X}
    (hT : MeasurePreserving T μ μ) (hc : Continuous T)
    (hvol : μ ≪ (μH[(k : ℝ)] : Measure X))
    {D : Set X} (hD : IsCompact D) (hsub : D ⊆ b.A) (hp : 0 < μ D) :
    ∃ d : ℝ, 0 < d ∧ 0 < modelVol du {u | ∃ᶠ n : ℕ in atTop,
      d ≤ (modelVol (k-du)).real (b.ρ '' (D ∩ T^[n] ⁻¹' D ∩ b.π ⁻¹' {u}))} := by
  let s (n : ℕ) := D ∩ T^[n] ⁻¹' D
  let c := fun x => (b.π x, b.ρ x)
  let H := b.π '' D
  let V := b.ρ '' D
  let ν := (modelVol du).restrict H
  let κ := (modelVol (k-du)).restrict V
  have hH : IsCompact H := hD.image_of_continuousOn (b.cont_π.mono hsub)
  have hV : IsCompact V := hD.image_of_continuousOn (b.cont_ρ.mono hsub)
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hH.measure_lt_top.ne
  let : IsFiniteMeasure κ := isFiniteMeasure_restrict.mpr hV.measure_lt_top.ne
  have hsc (n : ℕ) : IsCompact (s n) := hD.inter_right (hD.isClosed.preimage (hc.iterate n))
  have hss (n : ℕ) : s n ⊆ D := inter_subset_left
  have hms (n : ℕ) : MeasurableSet (c '' s n) :=
    ((hsc n).image_of_continuousOn ((b.cont_π.prodMk b.cont_ρ).mono
      ((hss n).trans hsub))).measurableSet
  obtain ⟨J, hJ⟩ := b.lower
  have hnull (Z : Set X) (hZ : Z ⊆ D) (hz : (ν.prod κ) (c '' Z) = 0) : μ Z = 0 := by
    have hZ' : Z ⊆ b.D := hZ.trans (hsub.trans b.sub)
    have hprod : c '' Z ⊆ H ×ˢ V := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨mem_image_of_mem _ (hZ hx), mem_image_of_mem _ (hZ hx)⟩
    unfold ν κ at hz
    rw [Measure.prod_restrict, Measure.restrict_apply'
      (hH.measurableSet.prod hV.measurableSet), inter_eq_self_of_subset_left hprod] at hz
    exact null_of_chart_prod_null b.dim hvol
      (fun x hx y hy => hJ x (hZ' hx) y (hZ' hy)) hz
  have hpos : 0 < μ.real D := ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)
  obtain ⟨a, ha, hret⟩ := positive_frequent_image_mass
    (fun n => (hsc n).measurableSet) hss (fun n => measure_ne_top _ _) hnull
    (half_pos (sq_pos_of_pos hpos)) (frequently_return_mass hT hD.measurableSet hp)
  obtain ⟨d, hd, hu⟩ := positive_frequent_slices hms ha hret
  refine ⟨d, hd, hu.trans_le ((Measure.restrict_le_self (μ := modelVol du) (s := H) _).trans (measure_mono ?_))⟩
  intro u hus
  refine hus.mono fun n hn => hn.trans ?_
  have heq : Prod.mk u ⁻¹' (c '' s n) = b.ρ '' (s n ∩ b.π ⁻¹' {u}) := by
    ext v
    constructor
    · rintro ⟨x, hx, he⟩
      exact ⟨x, ⟨hx, congrArg Prod.fst he⟩, congrArg Prod.snd he⟩
    · rintro ⟨x, ⟨hx, he⟩, rfl⟩
      exact ⟨x, hx, Prod.ext (show b.π x = u from he) rfl⟩
  have hsmall : b.ρ '' (s n ∩ b.π ⁻¹' {u}) ⊆ V :=
    image_mono (inter_subset_left.trans (hss n))
  unfold κ
  rw [heq, Measure.real_def, Measure.restrict_apply' hV.measurableSet,
    inter_eq_self_of_subset_left hsmall]
  exact le_rfl

end FastBox

end InvariantGraphs
