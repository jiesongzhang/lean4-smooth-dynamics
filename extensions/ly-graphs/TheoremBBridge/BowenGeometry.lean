import TheoremBRectangles
import ProductGeometry

/-!
# A two-sided orbit criterion for the metric rectangles of Theorem B

Work on a common full-measure set. For each direction and typical centre,
a reciprocal distortion bound on a small ball controls every time up to
the specified horizon. Conversely, points that shadow the centre for two
finite time intervals must be close at time zero. The four scales may
vary with the centre, provided the two rates on each side agree.

The construction uses a common finite observation with subexponential
boundary losses in *both* time directions. Its two words are stopped at
different deterministic times to match the metric scales.
-/

open MeasureTheory Filter Metric Set
open SmoothDynamics.BoundaryClearance SmoothDynamics.GrowthTransport
open SmoothDynamics.Subordinate LedrappierYoung
open scoped Topology ENNReal

namespace InvariantGraphs.Bowen

open ProductGeometry TwoSided

variable {X : Type} [MetricSpace X] {f : X → X} {T : X ≃ X}
    {S : Set X} {x : X} {a b c ε : ℝ} {w : ℕ → ℝ}

/-- A local bound for the distortion of all iterates through time n.
Only points in S on a shrinking neighbourhood of the centre are tested. -/
def Inner (f : X → X) (S : Set X) (x : X) (a : ℝ) : Prop :=
  ∃ r : ℕ → ℝ, HasRate r (-a) ∧ ∀ᶠ n in atTop, ∀ y ∈ S, dist x y < r n →
    ∀ i ≤ n, dist (f^[i] x) (f^[i] y) * r n ≤ dist x y

/-- The diameter estimate for a two-sided Bowen ball at a typical centre.
The two horizons need only be sufficiently large. -/
def Outer (T : X ≃ X) (S : Set X) (x : X) (a b ε : ℝ) : Prop :=
  ∃ u v : ℕ → ℝ, HasRate u (-a) ∧ HasRate v (-b) ∧
    ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∀ y ∈ S,
      (∀ i ≤ n, dist (T^[i] x) (T^[i] y) < ε) →
      (∀ i ≤ m, dist (T.symm^[i] x) (T.symm^[i] y) < ε) →
      dist x y < max (u n) (v m)

variable [MeasurableSpace X] {μ : Measure X}

/-- A purely metric hypothesis. No partition, entropy or dimension input. -/
structure Bounds (μ : Measure X) (T : X ≃ X) (S : Set X) (a b ε : ℝ) : Prop where
  pos : 0 < a
  inv_pos : 0 < b
  scale : 0 < ε
  full : ∀ᵐ x ∂μ, x ∈ S
  forward : ∀ᵐ x ∂μ, Inner T S x a
  backward : ∀ᵐ x ∂μ, Inner T.symm S x b
  diameter : ∀ᵐ x ∂μ, Outer T S x a b ε

/-- Equality of the observation is stable on balls of these widths. -/
def Clear {I : Type} (f : X → X) (p : X → I) (x : X) (w : ℕ → ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ) (y : X),
    dist (f^[n] x) y < δ * w n → p (f^[n] x) = p y

private theorem side {s t r : ℝ} (h : |s - t| < |s - r|) : s < r ↔ t < r := by
  constructor
  · intro hs
    rw [abs_of_neg (sub_neg.mpr hs)] at h
    linarith [(abs_lt.mp h).1]
  · intro ht
    by_contra! hs
    rw [abs_of_nonneg (sub_nonneg.mpr hs)] at h
    linarith [(abs_lt.mp h).2]

/-- The cut-selection argument of `BoundaryClearance.exists_fine_label`
works simultaneously for every endomorphism preserving the measure.
Only the exceptional set and the clearance constants depend on the map. -/
theorem observation [CompactSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (hε : 0 < ε) (hw : ∀ n, 0 < w n) (hs : Summable w) :
    ∃ p : Block X, (∀ x y, p.read x = p.read y → dist x y < ε) ∧
      ∀ f : X → X, MeasurePreserving f μ μ → ∀ᵐ x ∂μ, Clear f p.read x w := by
  classical
  obtain ⟨s, _, hfin, hcover⟩ := finite_cover_balls_of_compact
    (X := X) isCompact_univ (show 0 < ε / 4 by linarith)
  let := hfin.fintype
  let k := Fintype.card s
  let e : s ≃ Fin k := Fintype.equivFin s
  let z (i : Fin k) : X := e.symm i
  have hnet (x : X) : ∃ i, dist x (z i) < ε / 4 := by
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hcover (mem_univ x))
    refine ⟨e ⟨y, hy⟩, ?_⟩
    simpa only [z, Equiv.symm_apply_apply] using mem_ball.mp hxy
  have hfull : ∀ᵐ t : ℝ ∂volume, ∀ i, (∑' n, μ {x | |dist x (z i) - t| ≤ w n}) ≠ ∞ :=
    ae_all_iff.mpr fun i => ae_summable_layers μ
      (continuous_id.dist (continuous_const (y := z i))).measurable hs
  have hvol : volume (Ioo (ε / 4) (ε / 2)) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  obtain ⟨t, ht, hgood⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hvol
    (ae_restrict_of_ae hfull)
  let p (x : X) (i : Fin k) := decide (dist x (z i) < t)
  have hp : Measurable p := by
    refine measurable_pi_iff.mpr fun i => measurable_to_bool ?_
    simpa only [p, preimage, mem_singleton_iff, decide_eq_true_eq, id_eq] using
      (isOpen_lt (continuous_id.dist (continuous_const (y := z i)))
        (continuous_const (y := t))).measurableSet
  refine ⟨⟨Fin k → Bool, inferInstance, inferInstance, inferInstance, p, hp⟩, ?_, ?_⟩
  · intro x y hxy
    obtain ⟨i, hi⟩ := hnet x
    have hx : p x i = true := decide_eq_true (hi.trans ht.1)
    rw [show p x = p y from hxy] at hx
    have hy : dist y (z i) < t := of_decide_eq_true hx
    exact (dist_triangle_right x y (z i)).trans_lt (by linarith [ht.2])
  · intro f hf
    have hc : ∀ᵐ x ∂μ, ∀ i, ∃ δ : ℝ, 0 < δ ∧
        ∀ n, δ * w n ≤ |dist (f^[n] x) (z i) - t| := ae_all_iff.mpr fun i =>
      ae_clearance_of_summable (b := fun y => |dist y (z i) - t|) hf hw (hgood i)
    filter_upwards [hc] with x hx
    choose δ hδ hbound using hx
    obtain ⟨j, _⟩ := hnet x
    obtain ⟨l, _, hl⟩ := Finset.univ.exists_min_image δ ⟨j, Finset.mem_univ _⟩
    refine ⟨δ l, hδ l, fun n y hy => funext fun i => ?_⟩
    have hlt := (abs_dist_sub_le (f^[n] x) y (z i)).trans_lt
      (hy.trans_le ((mul_le_mul_of_nonneg_right (hl i (Finset.mem_univ _)) (hw n).le).trans
        (hbound i n)))
    change p (f^[n] x) i = p y i
    simp only [p, side hlt]

/-- Inner radii for words. A summable clearance loss with rate zero
costs nothing in the exponent, even with nonuniform distortion. -/
theorem Inner.word {p : Block X} (h : Inner T S x a) (ht : Measurable T)
    (hc : Clear T p.read x w) (hw : Antitone w) (hs : Summable w) (h0 : HasRate w 0) :
    ∃ u : ℕ → ℝ, HasRate u (-a) ∧
      ∀ᶠ n in atTop, ball x (u n) ∩ S ⊆ (centeredWord ht p.meas n).cell x := by
  obtain ⟨r, hr, hd⟩ := h
  obtain ⟨δ, hδ, hclear⟩ := hc
  have hz := hs.tendsto_atTop_zero.const_mul δ
  rw [mul_zero] at hz
  refine ⟨fun n => δ * w n * r n, ?_, ?_⟩
  · simpa only [zero_add] using ((hasRate_const hδ).mul h0).mul hr
  filter_upwards [hd, hr.1, hz.eventually_lt_const zero_lt_one] with n hn hp hh
  rintro y ⟨hy, hS⟩
  have hxy : dist x y < δ * w n * r n := (dist_comm x y).trans_lt (mem_ball.mp hy)
  have hsmall := hxy.trans_le (mul_le_of_le_one_left hp.le hh.le)
  funext i
  have hi := Nat.le_of_lt_succ i.isLt
  refine (hclear i.val _ (lt_of_mul_lt_mul_right ?_ hp.le)).symm
  exact (hn y hS hsmall _ hi).trans_lt (hxy.trans_le
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hw hi) hδ.le) hp.le))

/-- Relative lengths for balancing an orbit of rate a at scale c. -/
structure Horizon (a c : ℝ) (k : ℕ → ℕ) : Prop where
  le : ∀ n, k n ≤ n
  diverges : Tendsto k atTop atTop
  ratio : Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 (c / a))

theorem horizon (hc : 0 < c) (ha : c ≤ a) : ∃ k, Horizon a c k := by
  have hp := hc.trans_le ha
  obtain ⟨k, h, h₁, h₂⟩ := exists_horizon (div_pos hc hp) ((div_le_one hp).mpr ha)
  exact ⟨k, h, h₁, h₂⟩

variable {k l : ℕ → ℕ}

theorem Horizon.scale (hk : Horizon a c k) (ha : 0 < a) {u : ℕ → ℝ}
    (hu : HasRate u (-a)) : HasRate (fun n => u (k n)) (-c) := by
  simpa only [mul_neg, div_mul_cancel₀ _ ha.ne'] using rate_subseq hu hk.diverges hk.ratio

/-- The observation can be chosen independently of the two maps. -/
structure Regular (μ : Measure X) (p : Block X) (ε : ℝ) : Prop where
  fine : ∀ x y, p.read x = p.read y → dist x y < ε
  clear : ∃ w : ℕ → ℝ, (∀ n, 0 < w n) ∧ Antitone w ∧ Summable w ∧ HasRate w 0 ∧
    ∀ f : X → X, MeasurePreserving f μ μ → ∀ᵐ x ∂μ, Clear f p.read x w

theorem exists_regular [CompactSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (hε : 0 < ε) : ∃ p : Block X, Regular μ p ε := by
  obtain ⟨w, hw, hw', hs, h0⟩ := SingleRate.exists_slow
  obtain ⟨p, hp, hc⟩ := observation μ hε hw hs
  exact ⟨p, hp, w, hw, hw', hs, h0, hc⟩

theorem Bounds.symm (H : Bounds μ T S a b ε) : Bounds μ T.symm S b a ε := by
  refine ⟨H.inv_pos, H.pos, H.scale, H.full, H.backward, H.forward, ?_⟩
  filter_upwards [H.diameter] with x hx
  obtain ⟨u, v, hu, hv, N, hN⟩ := hx
  refine ⟨v, u, hv, hu, N, fun n hn m hm y hy hf hb => ?_⟩
  rw [max_comm]
  exact hN m hm n hn y hy hb hf

/-- The same alphabet realizes any two balanced time horizons. -/
theorem Bounds.words (H : Bounds μ T S a b ε) (ht : MeasurePreserving T μ μ)
    (hi : MeasurePreserving T.symm μ μ) {p : Block X} (hp : Regular μ p ε) :
    ∀ᵐ x ∂μ, ∀ ⦃c k l⦄, Horizon a c k → Horizon b c l →
        FitsAt S x (fun n => (centeredWord ht.measurable p.meas (k n)).cell x ∩
          (centeredWord hi.measurable p.meas (l n)).cell x) c := by
  obtain ⟨w, _, hw', hs, h0, hc⟩ := hp.clear
  filter_upwards [H.forward, H.backward, H.diameter, hc T ht, hc T.symm hi]
    with x hf hb hd h₁ h₂
  obtain ⟨r, hr, hf'⟩ := hf.word ht.measurable h₁ hw' hs h0
  obtain ⟨s, hs', hb'⟩ := hb.word hi.measurable h₂ hw' hs h0
  obtain ⟨u, v, hu, hv, N, hN⟩ := hd
  intro c k l hK hL
  refine ⟨fun n => min (r (k n)) (s (l n)), fun n => max (u (k n)) (v (l n)),
    rate_min (hK.scale H.pos hr) (hL.scale H.inv_pos hs'),
    rate_max (hK.scale H.pos hu) (hL.scale H.inv_pos hv), ?_⟩
  filter_upwards [hK.diverges.eventually hf', hL.diverges.eventually hb',
    hK.diverges.eventually (eventually_ge_atTop N),
    hL.diverges.eventually (eventually_ge_atTop N)] with n hf'' hb'' hNk hNl
  constructor
  · rintro y ⟨hy, hS⟩
    exact ⟨hf'' ⟨ball_subset_ball (min_le_left _ _) hy, hS⟩,
      hb'' ⟨ball_subset_ball (min_le_right _ _) hy, hS⟩⟩
  · rintro y ⟨⟨hy, hy'⟩, hS⟩
    rw [mem_ball, dist_comm]
    apply hN _ hNk _ hNl y hS
    · exact fun i hi => hp.fine _ _ (congrFun hy ⟨i, Nat.lt_succ_of_le hi⟩).symm
    · exact fun i hi => hp.fine _ _ (congrFun hy' ⟨i, Nat.lt_succ_of_le hi⟩).symm

end InvariantGraphs.Bowen
