import TheoremBBridge.BowenJointRate
import TheoremBBridge.BowenPullback

/-!
# Heterogeneous coordinate factors and metric comparison

A finite family of factors may have arbitrary correlations. If a
subfamily controls the metric of a measured image in both directions,
the two-sided mixed words for that subfamily fit pulled-back balls.
The comparison may be restricted to a conull set.
-/

open MeasureTheory Filter Set Metric
open SmoothDynamics.GrowthTransport SmoothDynamics.Subordinate
open LedrappierYoung
open scoped Topology

namespace InvariantGraphs.Bowen

open ProductGeometry TwoSided Family

noncomputable section

variable {ι : Type}

/-- Uniformize finitely many radius sequences while preserving the
common exponential rate. -/
theorem envelopes {u : ι → ℕ → ℝ} {c : ℝ} (hu : ∀ i, HasRate (u i) c) (s : Finset ι) :
    ∃ r t : ℕ → ℝ, HasRate r c ∧ HasRate t c ∧ ∀ i ∈ s, ∀ n, r n ≤ u i n ∧ u i n ≤ t n := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨_, _, hasRate_exp c, hasRate_exp c, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨r, t, hr, ht, h⟩ := ih
    refine ⟨_, _, rate_min (hu i) hr, rate_max (hu i) ht, fun j hj n => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact ⟨min_le_left _ _, le_max_left _ _⟩
    · exact ⟨(min_le_right _ _).trans (h j hj n).1, (h j hj n).2.trans (le_max_right _ _)⟩

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {T : X ≃ X}
    {Y : ι → Type} [∀ i, MetricSpace (Y i)] [∀ i, MeasurableSpace (Y i)]
    {a b : ι → ℝ}

/-- No metric is needed on the system carrying the joining. Each
coordinate must satisfy the one-rate-per-direction orbit criterion
for its own marginal measure. -/
structure Coordinates (μ : Measure X) (T : X ≃ X) (Y : ι → Type)
    [∀ i, MetricSpace (Y i)] [∀ i, MeasurableSpace (Y i)] (a b : ι → ℝ) where
  π : ∀ i, X → Y i
  g : ∀ i, Y i ≃ Y i
  m : ∀ i, Measure (Y i)
  S : ∀ i, Set (Y i)
  ε : ι → ℝ
  meas : ∀ i, Measurable (g i)
  inv : ∀ i, Measurable (g i).symm
  proj : ∀ i, MeasurePreserving (π i) μ (m i)
  comm : ∀ i, Function.Semiconj (π i) T (g i)
  bound : ∀ i, Bounds (m i) (g i) (S i) (a i) (b i) (ε i)

namespace Coordinates

variable (C : Coordinates μ T Y a b)

theorem backward (i : ι) : Function.Semiconj (C.π i) T.symm (C.g i).symm := by
  intro x
  apply (C.g i).injective
  rw [← C.comm i, T.apply_symm_apply, Equiv.apply_symm_apply]

def symm : Coordinates μ T.symm Y b a where
  π := C.π
  g := fun i => (C.g i).symm
  m := C.m
  S := C.S
  ε := C.ε
  meas := C.inv
  inv := C.meas
  proj := C.proj
  comm := C.backward
  bound := fun i => (C.bound i).symm

theorem marginal_ergodic (ht : Ergodic T μ) (i : ι) : Ergodic (C.g i) (C.m i) :=
  (C.proj i).ergodic_of_ergodic_semiconj ht (C.meas i) (C.comm i)

/-- Pull one finite observable per coordinate back to the joining. -/
def pull (p : ∀ i, Block (Y i)) (i : ι) : Block X :=
  ⟨(p i).I, inferInstance, inferInstance, inferInstance,
    (p i).read ∘ C.π i, (p i).meas.comp (C.proj i).measurable⟩

variable {Z : Type} [MetricSpace Z] {s : Finset ι} {φ : X → Z}

/-- The selected coordinates and the image control one another's
distances on a conull set. For the maximum metric both constants are one. -/
def Measures (φ : X → Z) (s : Finset ι) : Prop :=
  ∃ (D : Set X) (K L : ℝ), (∀ᵐ x ∂μ, x ∈ D) ∧ 0 < K ∧ 0 < L ∧
    ∀ x ∈ D, ∀ y ∈ D,
      (∀ i ∈ s, dist (C.π i x) (C.π i y) ≤ K * dist (φ x) (φ y)) ∧
      ∀ r : ℝ, 0 < r → (∀ i ∈ s, dist (C.π i x) (C.π i y) < r) →
        dist (φ x) (φ y) < L * r

variable [Fintype ι] {c : ℝ}

theorem centered_iff (p : ∀ i, Block (Y i)) (ht : Measurable T) (x y : X) (n : ℕ) :
    y ∈ (centered (C.pull p) ht a c s n).cell x ↔
      ∀ i ∈ s, C.π i y ∈ (centeredWord (C.meas i) (p i).meas (stop c (a i) n)).cell
        (C.π i x) := by
  rw [Family.centered_iff]
  have he (i : ι) (z : X) (j : ℕ) :
      (C.pull p i).read (T^[j] z) = (p i).read ((C.g i)^[j] (C.π i z)) :=
    congrArg (p i).read ((C.comm i).iterate_right j z)
  simp_rw [he]
  exact ⟨fun h i hi => funext fun j => h i hi _ (Nat.le_of_lt_succ j.isLt),
    fun h i hi j hj => congrFun (h i hi) ⟨j, Nat.lt_succ_of_le hj⟩⟩

/-- Combining coordinate comparisons does not require independence or
a bound on the number of orbit names meeting a ball. -/
theorem combine {R : ∀ i, X → ℕ → Set (Y i)}
    (hφ : C.Measures φ s) (hr : ∀ᵐ x ∂μ, ∀ i, FitsAt (C.S i) (C.π i x) (R i x) c) :
    ∃ E : Set X, (∀ᵐ x ∂μ, x ∈ E) ∧
      ∀ᵐ x ∂μ, FitsOver φ E x (fun n => {y | ∀ i ∈ s, C.π i y ∈ R i x n}) c := by
  obtain ⟨D, K, L, hD, hK, hL, hcmp⟩ := hφ
  have hS : ∀ᵐ x ∂μ, ∀ i, C.π i x ∈ C.S i := ae_all_iff.mpr fun i =>
    (C.proj i).quasiMeasurePreserving.ae (C.bound i).full
  refine ⟨D ∩ {x | ∀ i, C.π i x ∈ C.S i}, hD.and hS, ?_⟩
  filter_upwards [hD, hr] with x hx hh
  unfold FitsAt at hh
  choose u v hu hv hinc using hh
  obtain ⟨r, _, hr', _, hrb⟩ := envelopes hu s
  obtain ⟨_, t, _, ht', htb⟩ := envelopes hv s
  refine ⟨fun n => r n / K, fun n => L * t n, ?_, ?_, ?_⟩
  · simpa only [sub_zero] using hr'.div (hasRate_const hK)
  · simpa only [zero_add] using (hasRate_const hL).mul ht'
  have hall := eventually_all.mpr hinc
  filter_upwards [hall, ht'.1] with n hn htn
  constructor
  · rintro y ⟨hy, hyD, hyS⟩ i hi
    have hxy : dist (φ x) (φ y) < r n / K := (dist_comm _ _).trans_lt (mem_ball.mp hy)
    have hb : K * dist (φ x) (φ y) < r n := by
      rw [mul_comm]
      exact (lt_div_iff₀ hK).mp hxy
    apply (hn i).1
    rw [mem_inter_iff, mem_ball, dist_comm]
    exact ⟨((hcmp x hx y hyD).1 i hi).trans_lt (hb.trans_le (hrb i hi n).1), hyS i⟩
  · rintro y ⟨hy, hyD, hyS⟩
    rw [mem_preimage, mem_ball, dist_comm]
    apply (hcmp x hx y hyD).2 _ htn
    intro i hi
    rw [dist_comm]
    exact (mem_ball.mp ((hn i).2 ⟨hy i hi, hyS i⟩)).trans_le (htb i hi n).2

theorem fits (p : ∀ i, Block (Y i)) (hp : ∀ i, Regular (C.m i) (p i) (C.ε i))
    (ht : Ergodic T μ) (hi : Measurable T.symm)
    (hc : 0 < c) (ha : ∀ i, c ≤ a i) (hb : ∀ i, c ≤ b i) (hφ : C.Measures φ s) :
    ∃ E : Set X, (∀ᵐ x ∂μ, x ∈ E) ∧ ∀ᵐ x ∂μ, FitsOver φ E x (fun n =>
      (centered (C.pull p) ht.measurable a c s n).cell x ∩
      (centered (C.pull p) hi b c s n).cell x) c := by
  let R (i : ι) (x : X) (n : ℕ) :=
    (centeredWord (C.meas i) (p i).meas (stop c (a i) n)).cell (C.π i x) ∩
    (centeredWord (C.inv i) (p i).meas (stop c (b i) n)).cell (C.π i x)
  have hr : ∀ᵐ x ∂μ, ∀ i, FitsAt (C.S i) (C.π i x) (R i x) c := by
    refine ae_all_iff.mpr fun i => ?_
    have hg := (C.marginal_ergodic ht i).toMeasurePreserving
    have hg' : MeasurePreserving (C.g i).symm (C.m i) (C.m i) :=
      MeasurePreserving.symm ⟨C.g i, C.meas i, C.inv i⟩ hg
    filter_upwards [(C.proj i).quasiMeasurePreserving.ae ((C.bound i).words hg hg' (hp i))]
      with x hx using hx (horizon_stop hc (ha i)) (horizon_stop hc (hb i))
  obtain ⟨E, hE, hfit⟩ := C.combine hφ hr
  refine ⟨E, hE, ?_⟩
  filter_upwards [hfit] with x hx
  convert hx using 1
  funext n
  ext y
  rw [mem_inter_iff, C.centered_iff]
  have he := C.symm.centered_iff p hi (s := s) (c := c) x y n
  change (_ ∧ y ∈ (centered (C.symm.pull p) hi b c s n).cell x) ↔ _
  rw [he]
  exact ⟨fun h i hi => ⟨h.1 i hi, h.2 i hi⟩,
    fun h => ⟨fun i hi => (h i hi).1, fun i hi => (h i hi).2⟩⟩

variable [StandardBorelSpace X] [IsProbabilityMeasure μ]
    [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
    {ν : Measure Z} [IsProbabilityMeasure ν]

/-- Exact dimension as a weighted sum of finite-process entropies.
The target measure may be any image measured by the chosen subfamily. -/
theorem observer_exact (p : ∀ i, Block (Y i)) (hp : ∀ i, Regular (C.m i) (p i) (C.ε i))
    (ht : Ergodic T μ) (hφ : MeasurePreserving φ μ ν) (hm : C.Measures φ s) :
    InvariantGraphs.LedrappierYoung.Exact ν
      (weighted a (entropy μ (C.pull p) ht.measurable) s +
       weighted b (entropy μ (C.pull p) (GeometricBound.inverse_measurable ht.measurable)) s) := by
  have hi := GeometricBound.inverse_measurable ht.measurable
  obtain ⟨c, hc, ha, hb⟩ : ∃ c, 0 < c ∧ (∀ i, c ≤ a i) ∧ ∀ i, c ≤ b i := by
    by_cases hn : Nonempty ι
    · obtain ⟨i, _, h⟩ := Finset.univ.exists_min_image (fun i => min (a i) (b i))
        (Finset.univ_nonempty_iff.mpr hn)
      exact ⟨_, lt_min (C.bound i).pos (C.bound i).inv_pos,
        fun j => (h j (Finset.mem_univ _)).trans (min_le_left _ _),
        fun j => (h j (Finset.mem_univ _)).trans (min_le_right _ _)⟩
    · exact ⟨1, zero_lt_one, fun i => (hn ⟨i⟩).elim, fun i => (hn ⟨i⟩).elim⟩
  obtain ⟨E, hE, hfit⟩ := C.fits p hp ht hi hc ha hb hm
  exact exact_of_pullback hφ hc hE hfit (joint_rate (C.pull p) ht hi hc ha hb s)

end Coordinates
end
end InvariantGraphs.Bowen
