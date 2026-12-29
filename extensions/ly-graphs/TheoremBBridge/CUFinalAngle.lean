import TheoremDAngle

/-!
# A common full set of centers for every fast-leaf threshold

The intrinsic balls shrink when the threshold grows. At a typical
point, compare a whole interval of thresholds with its two rational
endpoints. The positive limiting exponent forces nonzero oscillation
at the upper endpoint at all sufficiently small radii. This permits
taking logarithms and proves local uniformity on the open gap.
-/

open MeasureTheory Manifold Filter Set
open scoped Topology
open InvariantGraphs InvariantGraphs.DOscillation

namespace LedrappierYoung.Vertical

noncomputable section

variable {X Z : Type} [MetricSpace X] [MetricSpace Z] {f : X ≃ X}
    {φ : X → Z} {r p q : ℝ} {x : X}

/-- Raising the cutoff tightens every backward tube along the path. -/
theorem leafBall_threshold (h : p ≤ q) :
    leafBall f q r x ⊆ leafBall f p r x := by
  rintro y ⟨γ,hx,hy,hL,hc⟩
  refine ⟨γ,hx,hy,hL,?_⟩
  intro u hu R hR
  filter_upwards [hc u hu R hR] with v hv
  intro i
  exact (hv i).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg h) (Nat.cast_nonneg i))) hR.le)

omit [MetricSpace X] in
private theorem angle_bdd (φ : X → Z) (x : X) (A : Set X) :
    BddAbove ((fun y => chordAngle (dist (φ x) (φ y))) '' A) := by
  refine ⟨Real.pi,?_⟩
  rintro _ ⟨y,_,rfl⟩
  unfold chordAngle
  linarith only [Real.arcsin_le_pi_div_two (dist (φ x) (φ y) / 2)]

theorem arcAngleOsc_antitone (f : X ≃ X) (φ : X → Z) (x : X) (hr : 0 < r)
    (h : p ≤ q) : arcAngleOsc f q φ x r ≤ arcAngleOsc f p φ x r :=
  csSup_le_csSup (angle_bdd φ x _) (Set.Nonempty.image _ ⟨x,mem_leafBall_self hr⟩)
    (image_mono (leafBall_threshold h))

theorem arcAngleOsc_nonneg (f : X ≃ X) (φ : X → Z) (x : X) (q : ℝ) (hr : 0 < r) :
    0 ≤ arcAngleOsc f q φ x r := by
  have h : 0 ≤ chordAngle (dist (φ x) (φ x)) := by simp [chordAngle]
  exact h.trans (le_csSup (angle_bdd φ x _) (mem_image_of_mem _ (mem_leafBall_self hr)))

variable {c a κ : ℝ}

private theorem between_thresholds (hκ : 0 < κ)
    (hp : Tendsto (fun r => Real.log (arcAngleOsc f p φ x r) / Real.log r)
      (𝓝[>] 0) (𝓝 κ))
    (hq : Tendsto (fun r => Real.log (arcAngleOsc f q φ x r) / Real.log r)
      (𝓝[>] 0) (𝓝 κ)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ t ∈ Ioo p q,
      dist κ (Real.log (arcAngleOsc f t φ x r) / Real.log r) < ε := by
  filter_upwards [hp.eventually (lt_mem_nhds (sub_lt_self κ hε)),
    hq.eventually (gt_mem_nhds (lt_add_of_pos_right κ hε)),
    hq.eventually (lt_mem_nhds hκ),
    self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
    with r hl hu hz hr hs
  have hpos : 0 < arcAngleOsc f q φ x r := by
    refine lt_of_le_of_ne (arcAngleOsc_nonneg f φ x q hr) fun he => ?_
    rw [← he,Real.log_zero,zero_div] at hz
    exact lt_irrefl _ hz
  intro t ht
  have h₁ := arcAngleOsc_antitone f φ x hr ht.1.le
  have h₂ := arcAngleOsc_antitone f φ x hr ht.2.le
  have hn := (Real.log_neg hr hs).le
  have lo := div_le_div_of_nonpos_of_le hn (Real.log_le_log (hpos.trans_le h₂) h₁)
  have hi := div_le_div_of_nonpos_of_le hn (Real.log_le_log hpos h₂)
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [hl,hu,lo,hi]

variable [MeasurableSpace X] {μ : Measure X}

/-- One full set works for all thresholds, with uniform convergence on
every compact subinterval of the open gap. -/
theorem simultaneous_angle (hκ : 0 < κ)
    (h : ∀ t : ℝ, c < t → t < a → ∀ᵐ x ∂μ, Tendsto
      (fun r => Real.log (arcAngleOsc f t φ x r) / Real.log r) (𝓝[>] 0) (𝓝 κ)) :
    ∀ᵐ x ∂μ, TendstoLocallyUniformlyOn
      (fun r t => Real.log (arcAngleOsc f t φ x r) / Real.log r)
      (fun _ => κ) (𝓝[>] 0) (Ioo c a) := by
  have hr : ∀ᵐ x ∂μ, ∀ t : ℚ, c < (t:ℝ) → (t:ℝ) < a → Tendsto
      (fun r => Real.log (arcAngleOsc f t φ x r) / Real.log r) (𝓝[>] 0) (𝓝 κ) := by
    apply ae_all_iff.mpr
    intro t
    by_cases ht : c < (t:ℝ) ∧ (t:ℝ) < a
    · exact (h _ ht.1 ht.2).mono fun _ hx _ _ => hx
    exact .of_forall fun _ hi hj => (ht ⟨hi,hj⟩).elim
  filter_upwards [hr] with x hx
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε t ht
  obtain ⟨p,hp,hpt⟩ := exists_rat_btwn ht.1
  obtain ⟨q,htq,hq⟩ := exists_rat_btwn ht.2
  exact ⟨Ioo (p:ℝ) (q:ℝ), mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hpt htq),
    between_thresholds hκ (hx p hp (hpt.trans ht.2))
      (hx q (ht.1.trans htq) hq) ε hε⟩

end
end LedrappierYoung.Vertical
