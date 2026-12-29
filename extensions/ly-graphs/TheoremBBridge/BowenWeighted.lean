import TheoremBBridge.BowenDimension
import LedrappierYoung.Insertion

/-!
# Conditional word rates for an unordered finite family of observations

For each scale, read coordinate i up to a time proportional to the
reciprocal of its rate. The cost is a sum of successive entropy
increments of the slow coordinates, with equal rates grouped together.
This formulation does not require an ordering of the coordinates
and allows the two time directions to order them differently.
-/

open MeasureTheory Filter Set
open SmoothDynamics.GrowthTransport SmoothDynamics.Subordinate
open SmoothDynamics.ConditionalPlaques LedrappierYoung
open scoped Topology

namespace InvariantGraphs.Bowen

open PartitionBridge

noncomputable section
variable {ι X : Type}

/-- Weighted entropy increments indexed by distinct rates. The set of
slow coordinates is always taken relative to the chosen subsystem s. -/
def weighted (a : ι → ℝ) (h : Finset ι → ℝ) (s : Finset ι) : ℝ :=
  ∑ r ∈ s.image a,
    (h (s.filter fun i => a i ≤ r) - h (s.filter fun i => a i < r)) / r

@[simp] theorem weighted_empty (a : ι → ℝ) (h : Finset ι → ℝ) :
    weighted a h ∅ = 0 := by simp [weighted]

/-- Removing all fastest coordinates at once gives one relative cost. -/
theorem weighted_drop {a : ι → ℝ} (h : Finset ι → ℝ)
    {s : Finset ι} {r : ℝ} (hr : r ∈ s.image a) (hmax : ∀ i ∈ s, a i ≤ r) :
    weighted a h s = weighted a h (s.filter fun i => a i < r) +
      (h s - h (s.filter fun i => a i < r)) / r := by
  let d := s.filter fun i => a i < r
  have him : s.image a = insert r (d.image a) := by
    ext t
    constructor
    · intro h
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
      rcases (hmax i hi).eq_or_lt with he | hl
      · exact Finset.mem_insert.mpr (.inl he)
      · exact Finset.mem_insert.mpr (.inr
          (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hl⟩, rfl⟩))
    · intro h
      rcases Finset.mem_insert.mp h with rfl | ht
      · exact hr
      · exact Finset.image_mono a (Finset.filter_subset _ _) ht
  have hn : r ∉ d.image a := by
    intro h
    obtain ⟨i, hi, he⟩ := Finset.mem_image.mp h
    exact (Finset.mem_filter.mp hi).2.ne he
  unfold weighted
  rw [him, Finset.sum_insert hn, Finset.filter_true_of_mem hmax, add_comm]
  refine congrArg (· + _) (Finset.sum_congr rfl fun t ht => ?_)
  have hl : t < r := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
    exact (Finset.mem_filter.mp hi).2
  have h₁ : (s.filter fun i => a i ≤ t) = d.filter fun i => a i ≤ t := by
    ext i
    simp only [d, Finset.mem_filter]
    exact ⟨fun h => ⟨⟨h.1, h.2.trans_lt hl⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  have h₂ : (s.filter fun i => a i < t) = d.filter fun i => a i < t := by
    ext i
    simp only [d, Finset.mem_filter]
    exact ⟨fun h => ⟨⟨h.1, h.2.trans hl⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  rw [h₁, h₂]

/-- Deterministic horizons for all coordinates. -/
def stop (c r : ℝ) (n : ℕ) : ℕ := ⌊c / r * n⌋₊

theorem horizon_stop {c r : ℝ} (hc : 0 < c) (hr : c ≤ r) : Horizon r c (stop c r) := by
  have hpos := hc.trans_le hr
  have h := div_pos hc hpos
  exact ⟨fun n => Nat.floor_le_of_le
      (mul_le_of_le_one_left (Nat.cast_nonneg n) ((div_le_one hpos).mpr hr)),
    tendsto_nat_floor_mul_atTop _ h,
    (tendsto_nat_floor_mul_div_atTop h.le).comp tendsto_natCast_atTop_atTop⟩

theorem stop_anti {c r t : ℝ} (hc : 0 < c) (hr : 0 < r) (ht : r ≤ t) (n : ℕ) :
    stop c t n ≤ stop c r n :=
  Nat.floor_mono (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left hc.le hr ht) (Nat.cast_nonneg _))

namespace Family

open scoped Classical

variable [Fintype ι] [MeasurableSpace X] {T : X ≃ X}
    (p : ι → Block X) (ht : Measurable T)

/-- Read every coordinate at the current time. -/
def joint : Block X :=
  ⟨(i : ι) → (p i).I, inferInstance, inferInstance, inferInstance,
    fun x i => (p i).read x, measurable_pi_iff.mpr fun i => (p i).meas⟩

/-- Restriction of the common alphabet to any subfamily. -/
def keep (s : Finset ι) (u : (joint p).I) : (i : s) → (p i).I := fun i => u i

theorem keep_meas (s : Finset ι) : Measurable (keep p s) := measurable_of_countable _

theorem keep_mono {s d : Finset ι} (hd : d ⊆ s) :
    Function.FactorsThrough (keep p d) (keep p s) :=
  fun _ _ h => funext fun i => congrFun h ⟨i, hd i.prop⟩

def part (s : Finset ι) : Block X :=
  ⟨(i : s) → (p i).I, inferInstance, inferInstance, inferInstance,
    keep p s ∘ (joint p).read, (keep_meas p s).comp (joint p).meas⟩

/-- Simultaneous words of unequal lengths, starting at time one. -/
def mixed (a : ι → ℝ) (c : ℝ) (s : Finset ι) (n : ℕ) : Block X :=
  ⟨(i : s) → Fin (stop c (a i) n) → (p i).I, inferInstance, inferInstance, inferInstance,
    fun x i j => (p i).read (T^[j.val+1] x),
    measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j =>
      (p i).meas.comp (ht.iterate (j.val+1))⟩

variable {p ht} {a : ι → ℝ} {c r : ℝ} {s : Finset ι} {n m : ℕ} {x y : X}

theorem mixed_iff : y ∈ (mixed p ht a c s n).cell x ↔
    ∀ i ∈ s, ∀ j < stop c (a i) n, (p i).read (T^[j+1] y) = (p i).read (T^[j+1] x) :=
  ⟨fun h i hi j hj => congrFun (congrFun h ⟨i, hi⟩) ⟨j, hj⟩,
    fun h => funext fun i => funext fun j => h i i.prop j j.isLt⟩

theorem word_iff : y ∈ (word ht (part p s).meas m).cell x ↔
    ∀ i ∈ s, ∀ j < m, (p i).read (T^[j+1] y) = (p i).read (T^[j+1] x) :=
  ⟨fun h i hi j hj => congrFun (congrFun h ⟨j, hj⟩) ⟨i, hi⟩,
    fun h => funext fun j => funext fun i => h i i.prop j j.isLt⟩

theorem mixed_upper (hc : 0 < c) (ha : ∀ i ∈ s, c ≤ a i) :
    (mixed p ht a c s n).Coarser (word ht (part p s).meas n) := by
  intro y x h
  exact mixed_iff.mpr fun i hi j hj => word_iff.mp h i hi j
    (hj.trans_le ((horizon_stop hc (ha i hi)).le n))

theorem mixed_lower (hc : 0 < c) (ha : ∀ i ∈ s, c ≤ a i) (hr : ∀ i ∈ s, a i ≤ r) :
    (word ht (part p s).meas (stop c r n)).Coarser (mixed p ht a c s n) := by
  intro y x h
  exact word_iff.mpr fun i hi j hj => mixed_iff.mp h i hi j
    (hj.trans_le (stop_anti hc (hc.trans_le (ha i hi)) (hr i hi) n))

theorem mixed_drop (hc : 0 < c) (ha : ∀ i ∈ s, c ≤ a i) (hr : ∀ i ∈ s, a i ≤ r) :
    (mixed p ht a c s n).cell x =
      ((mixed p ht a c (s.filter fun i => a i < r) n).pair
        (word ht (part p s).meas (stop c r n))).cell x := by
  rw [Block.pair_cell]
  ext y
  constructor
  · intro h
    exact ⟨mixed_iff.mpr fun i hi => mixed_iff.mp h i (Finset.mem_filter.mp hi).1,
      mixed_lower hc ha hr h⟩
  · rintro ⟨h₁, h₂⟩
    refine mixed_iff.mpr fun i hi => ?_
    rcases (hr i hi).eq_or_lt with he | hl
    · rw [he]
      exact word_iff.mp h₂ i hi
    · exact mixed_iff.mp h₁ i (Finset.mem_filter.mpr ⟨hi, hl⟩)

variable [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

def entropy (μ : Measure X) [IsProbabilityMeasure μ] (p : ι → Block X)
    (ht : Measurable T) (s : Finset ι) : ℝ := pastEntropy μ ht (part p s).meas

/-- Simultaneously revealing all coordinates up to their own horizons
costs the weighted sum, conditional on the full past of the joint process. -/
theorem mixed_rate (p : ι → Block X) (ht : Ergodic T μ) (hi : Measurable T.symm)
    (hc : 0 < c) (ha : ∀ i, c ≤ a i) (s : Finset ι) :
    ∀ᵐ x ∂μ, HasRate (fun n => (mixed p ht.measurable a c s n).mass
      (past T (joint p).read) μ x) (-(c * weighted a (entropy μ p ht.measurable) s)) := by
  classical
  induction s using Finset.strongInductionOn with | _ s ih
  by_cases hs : s.Nonempty
  · obtain ⟨j, hj, hmax⟩ := s.exists_max_image a hs
    let r := a j
    let d := s.filter fun i => a i < r
    have hd : d ⊂ s := by
      refine ⟨Finset.filter_subset _ _, fun h => ?_⟩
      exact lt_irrefl r (Finset.mem_filter.mp (h hj)).2
    have hk := horizon_stop hc (ha j)
    have hmax' (i) (hi : i ∈ d) : a i ≤ r := (Finset.mem_filter.mp hi).2.le
    have hleft := insert_word ht hi (joint p).meas (keep_meas p d) (keep_meas p s)
      (keep_mono p hd.1) hk.le hk.diverges hk.ratio
      (D := mixed p ht.measurable a c d)
      (fun n => mixed_lower (p := p) (ht := ht.measurable) (n := n)
        hc (fun i _ => ha i) hmax')
      (fun n => mixed_upper (p := p) (ht := ht.measurable) (n := n)
        (s := d) hc (fun i _ => ha i)) (ih d hd)
    have hr : r ∈ s.image a := Finset.mem_image.mpr ⟨j, hj, rfl⟩
    rw [weighted_drop _ hr hmax, mul_add]
    filter_upwards [hleft] with x hx
    have he (n : ℕ) : (mixed p ht.measurable a c s n).mass (past T (joint p).read) μ x =
        ((mixed p ht.measurable a c d n).pair
          (word ht.measurable (part p s).meas (stop c r n))).mass (past T (joint p).read) μ x := by
      unfold Block.mass
      rw [mixed_drop hc (fun i _ => ha i) hmax]
    simp_rw [he]
    rw [show ∀ u : ℝ, c * (u / r) = c / r * u by intro u; ring]
    exact hx
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, weighted_empty, mul_zero, neg_zero]
    apply ae_of_all
    intro x
    have he (n : ℕ) : (mixed p ht.measurable a c ∅ n).cell x = univ :=
      eq_univ_of_forall fun _ => mixed_iff.mpr fun i h => (Finset.notMem_empty i h).elim
    simp_rw [Block.mass, he, probReal_univ]
    exact hasRate_const zero_lt_one

end Family
end
end InvariantGraphs.Bowen
