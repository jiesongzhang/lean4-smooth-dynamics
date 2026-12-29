import TheoremBBridge.CUFinalAngle

/-!
# Consequences of the angular exponent

Inside any compact set of cutoffs the angular exponent gives uniform
power estimates on the unoriented chord distance. Every smaller
exponent gives a little-o bound on the intrinsic balls. For each larger
exponent and every sufficiently small radius the ball contains a point
violating the proposed bound. The latter assertion also rules out the
pointwise Hölder bound in the ambient metric.
-/

open MeasureTheory Filter Set
open scoped Topology
open InvariantGraphs InvariantGraphs.DOscillation

namespace LedrappierYoung.Vertical

noncomputable section

variable {κ β : ℝ} {W : ℝ → ℝ → ℝ} {A : Set ℝ}

private theorem power_zero {s : ℝ} (hs : 0 < s) :
    Tendsto (fun r : ℝ => r^s) (𝓝[>] 0) (𝓝 0) := by
  have h := (Real.continuousAt_rpow_const 0 s (.inr hs.le)).tendsto
  rw [Real.zero_rpow hs.ne'] at h
  exact h.mono_left nhdsWithin_le_nhds

private theorem uniform_upper
    (h : TendstoUniformlyOn (fun r t => Real.log (W r t) / Real.log r)
      (fun _ => κ) (𝓝[>] 0) A) (hβ : β < κ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ t ∈ A, W r t < ε * r^β := by
  let s := (κ-β)/2
  have hs : 0 < s := by unfold s; linarith
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h s hs,
    (power_zero hs).eventually (gt_mem_nhds hε),self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with r hu he hr hr'
  change 0 < r at hr
  intro t ht
  rcases le_or_gt (W r t) 0 with hn | hp
  · exact hn.trans_lt (mul_pos hε (Real.rpow_pos_of_pos hr _))
  have hd := hu t ht
  rw [Real.dist_eq,abs_lt] at hd
  have hl : s + β < Real.log (W r t) / Real.log r := by
    unfold s at *
    linarith only [hd.2]
  refine lt_trans (b := r ^ (s + β)) ?_ ?_
  · rw [← Real.log_lt_log_iff hp (Real.rpow_pos_of_pos hr _),Real.log_rpow hr]
    exact (lt_div_iff_of_neg (Real.log_neg hr hr')).mp hl
  rw [Real.rpow_add hr]
  exact mul_lt_mul_of_pos_right he (Real.rpow_pos_of_pos hr _)

private theorem uniform_lower
    (h : TendstoUniformlyOn (fun r t => Real.log (W r t) / Real.log r)
      (fun _ => κ) (𝓝[>] 0) A) (hn : ∀ r > 0, ∀ t, 0 ≤ W r t)
    (hκ : 0 < κ) (hβ : κ < β) (C : ℝ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ t ∈ A, C * r^β < W r t := by
  let s := (β-κ)/2
  have hs : 0 < s := by unfold s; linarith
  have hc := (power_zero hs).const_mul C
  rw [mul_zero] at hc
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h (min s κ) (lt_min hs hκ),
    hc.eventually (gt_mem_nhds zero_lt_one),self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with r hu he hr hr'
  change 0 < r at hr
  intro t ht
  have hd := hu t ht
  rw [Real.dist_eq,abs_lt] at hd
  have hp : 0 < W r t := by
    refine lt_of_le_of_ne (hn r hr t) ?_
    intro hz
    rw [← hz,Real.log_zero,zero_div,sub_zero] at hd
    exact (not_lt_of_ge (min_le_right _ _)) hd.2
  have hl : Real.log (W r t) / Real.log r < β-s := by
    unfold s at *
    linarith only [hd.1,min_le_left ((β-κ)/2) κ]
  refine lt_trans (b := r ^ (β - s)) ?_ ?_
  · have hv := mul_lt_mul_of_pos_right he (Real.rpow_pos_of_pos hr (β - s))
    rwa [mul_assoc,← Real.rpow_add hr,add_sub_cancel,one_mul] at hv
  rw [← Real.log_lt_log_iff (Real.rpow_pos_of_pos hr _) hp,Real.log_rpow hr]
  exact (div_lt_iff_of_neg (Real.log_neg hr hr')).mp hl

variable {X Z : Type} [MetricSpace X] [MetricSpace Z] {f : X ≃ X}
    {φ : X → Z} {x : X} {a c : ℝ}

/-- Pointwise power estimates on the fast-leaf balls, simultaneous
for an entire compact set of cutoffs. -/
def SharpLeafExponent (f : X ≃ X) (φ : X → Z) (x : X) (A : Set ℝ) (κ : ℝ) : Prop :=
  (∀ β : ℝ, β < κ → ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ t ∈ A,
    ∀ y ∈ leafBall f t r x, dist (φ x) (φ y) < ε * r^β) ∧
  (∀ β : ℝ, κ < β → ∀ C : ℝ, ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ t ∈ A,
    ∃ y ∈ leafBall f t r x, C * r^β < dist (φ x) (φ y))

theorem sharp_of_angle (hκ : 0 < κ) (hb : ∀ x y, dist (φ x) (φ y) ≤ 2)
    (h : TendstoLocallyUniformlyOn (fun r t => Real.log (arcAngleOsc f t φ x r) / Real.log r)
      (fun _ => κ) (𝓝[>] 0) (Ioo c a)) (hA : A ⊆ Ioo c a) (hK : IsCompact A) :
    SharpLeafExponent f φ x A κ := by
  have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_Ioo).mp h A hA hK
  let w := fun r t => arcAngleOsc f t φ x r
  constructor
  · intro b hβ ε hε
    filter_upwards [uniform_upper (W := w) hu hβ hε] with r hr
    intro t ht y hy
    have hbd : BddAbove ((fun z => chordAngle (dist (φ x) (φ z))) '' leafBall f t r x) := by
      refine ⟨Real.pi,?_⟩
      rintro _ ⟨z,_,rfl⟩
      unfold chordAngle
      linarith only [Real.arcsin_le_pi_div_two (dist (φ x) (φ z) / 2)]
    exact ((chordAngle_bounds _ dist_nonneg (hb x y)).1.trans
      (le_csSup hbd (mem_image_of_mem _ hy))).trans_lt (hr t ht)
  intro b hβ C
  have hw (r : ℝ) (hr : 0 < r) (t : ℝ) := arcAngleOsc_nonneg f φ x t hr
  filter_upwards [uniform_lower (W := w) hu hw hκ hβ (Real.pi/2 * C),
    self_mem_nhdsWithin] with r hh hr
  intro t ht
  have hsup := hh t ht
  rw [mul_assoc] at hsup
  obtain ⟨_,⟨y,hy,rfl⟩,he⟩ := exists_lt_of_lt_csSup
    (Set.Nonempty.image (fun z => chordAngle (dist (φ x) (φ z)))
      (show (leafBall f t r x).Nonempty from ⟨x,mem_leafBall_self hr⟩)) hsup
  exact ⟨y,hy,lt_of_mul_lt_mul_left
    (he.trans_le (chordAngle_bounds _ dist_nonneg (hb x y)).2) (by positivity)⟩

theorem SharpLeafExponent.ambient_obstruction
    (h : SharpLeafExponent f φ x A κ) (ht : A.Nonempty) (hκ : 0 < κ)
    (hβ : κ < β) {C : ℝ} (hC : 0 ≤ C) :
    ∃ᶠ y in 𝓝[≠] x, C * dist x y ^ β < dist (φ x) (φ y) := by
  obtain ⟨t,ht⟩ := ht
  intro he
  have hf : ∀ᶠ y in 𝓝 x, y ≠ x → ¬C * dist x y ^ β < dist (φ x) (φ y) :=
    eventually_nhdsWithin_iff.mp he
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp hf
  obtain ⟨r,hr,hr'⟩ := ((h.2 β hβ C).and
    (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ))).exists
  obtain ⟨y,hy,hu⟩ := hr t ht
  have hxy := leafBall_dist_lt hy
  have hl := (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow dist_nonneg hxy.le (hκ.trans hβ).le) hC).trans_lt hu
  have hne : y ≠ x := by
    intro heq
    rw [heq,dist_self,dist_self] at hl
    exact (not_lt_of_ge (mul_nonneg hC (Real.rpow_nonneg (le_refl 0) _))) hl
  exact hd (by rw [dist_comm]; exact hxy.trans hr') hne hl

variable [MeasurableSpace X] {μ : Measure X}

/-- Pointwise estimates at all admissible cutoffs and the failure of
every higher ambient Hölder estimate on the same full set of centers. -/
theorem power_of_angular_limit (hc : 0 < c) (ha : 2*c < a)
    (hb : ∀ x y, dist (φ x) (φ y) ≤ 2)
    (h : ∀ᵐ x ∂μ, TendstoLocallyUniformlyOn
      (fun r t => Real.log (arcAngleOsc f t φ x r) / Real.log r)
      (fun _ => 1-c/a) (𝓝[>] 0) (Ioo c a)) :
    let κ := 1 - c/a
    1/2 < κ ∧ κ < 1 ∧
    ∀ᵐ x ∂μ,
      (∀ K : Set ℝ, K ⊆ Ioo c a → IsCompact K → SharpLeafExponent f φ x K κ) ∧
      (∀ β : ℝ, κ < β → ∀ C : ℝ, 0 ≤ C →
        ∃ᶠ y in 𝓝[≠] x, C * dist x y ^ β < dist (φ x) (φ y)) := by
  have hap : 0 < a := by linarith
  have hs : c/a < 1/2 := (div_lt_iff₀ hap).mpr (by linarith)
  have hk : 0 < 1-c/a := by linarith
  refine ⟨by linarith,sub_lt_self _ (div_pos hc hap),?_⟩
  filter_upwards [h] with x hx
  have hsharp := fun (K : Set ℝ) (hK : K ⊆ Ioo c a) (hKc : IsCompact K) =>
    sharp_of_angle hk hb hx hK hKc
  refine ⟨hsharp,?_⟩
  intro b hβ C hC
  obtain ⟨t,ht,ht'⟩ := exists_between (show c < a by linarith)
  have htK := hsharp {t} (Set.singleton_subset_iff.mpr ⟨ht,ht'⟩) isCompact_singleton
  exact htK.ambient_obstruction (Set.singleton_nonempty _) hk hβ hC

end
end LedrappierYoung.Vertical
