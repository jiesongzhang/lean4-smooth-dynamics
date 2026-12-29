import PesinBridge.GraphSubordinate
import PesinBridge.Conditioning

/-!
# Positive conditional overlap of subordinate partitions

Inside a fixed fast leaf every finite initial piece of a backward orbit
varies continuously. Countably many bounds on the remaining tail suffice
to test arbitrarily narrow tubes. On each such piece almost every point
belongs to the support of the restricted measure.
-/

open Filter Topology MeasureTheory ProbabilityTheory Set
open SmoothDynamics.ConditionalPlaques SmoothDynamics.ConditionalTower

namespace InvariantGraphs

/-- At almost every point of a fixed fast leaf, every positive-radius
backward tube has positive mass. The measure can be arbitrary. -/
theorem ae_tube_pos_on_fastLeaf {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {f : X ≃ X} (hi : Continuous f.symm)
    (ρ : Measure X) (x : X) (t : ℝ) :
    ∀ᵐ y ∂ρ, y ∈ FastLeaf f t x → ∀ r : ℝ, 0 < r → 0 < ρ (Tube f t r y) := by
  let S (q : ℚ) (k : ℕ) := {y : X | ∀ i : ℕ, k ≤ i →
    dist (f.symm^[i] x) (f.symm^[i] y) ≤ (q : ℝ) * Real.exp (-t * i)}
  have hm (q : ℚ) (k : ℕ) : MeasurableSet (S q k) := by
    unfold S
    simp only [Set.ofPred_forall]
    exact (isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_le (continuous_const.dist (hi.iterate i)) continuous_const).measurableSet
  have hall : ∀ᵐ y ∂ρ, ∀ q k, y ∈ S q k → y ∈ (ρ.restrict (S q k)).support :=
    ae_all_iff.mpr fun q => ae_all_iff.mpr fun k =>
      (ae_restrict_iff' (hm q k)).mp Measure.support_mem_ae
  filter_upwards [hall] with y hy hleaf r hr
  obtain ⟨q, hq, hqr⟩ := exists_rat_btwn (half_pos hr)
  rw [fastLeaf_eq] at hleaf
  obtain ⟨k, hk⟩ := eventually_atTop.mp
    (SmoothDynamics.FastLeaves.eventually_dist_lt hleaf hq
      (R := fun i => (q : ℝ) * Real.exp (-t * i)) (.of_forall fun _ => le_rfl))
  have hys : y ∈ S q k := fun i hi' => (hk i hi').le
  let U := {z : X | ∀ i ∈ Iio k, dist (f.symm^[i] y) (f.symm^[i] z) <
    r * Real.exp (-t * i)}
  have hu : U ∈ 𝓝 y := by
    refine (eventually_all_finite (finite_Iio k)).mpr fun i _ => ?_
    exact (continuousAt_const.dist (hi.iterate i).continuousAt).eventually_lt_const
      (by simpa using mul_pos hr (Real.exp_pos (-t * i)))
  have hp := (Measure.mem_support_iff_forall y).mp (hy q k hys) U hu
  rw [Measure.restrict_apply' (hm q k)] at hp
  refine hp.trans_le (measure_mono ?_)
  intro z hz i
  rcases lt_or_ge i k with hik | hki
  · exact (hz.1 i hik).le
  · refine (dist_triangle_left _ _ (f.symm^[i] x)).trans ?_
    refine (add_le_add (hys i hki) (hz.2 i hki)).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

variable {X Y B : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [mY : MeasurableSpace Y] [StandardBorelSpace Y]
    [MeasurableSpace B] [StandardBorelSpace B] {μ : Measure X} [IsProbabilityMeasure μ]
    {a : X → Y} {b : X → B} {f : X ≃ X} {t : ℝ}

/-- The conditional measure on almost every atom of the first partition
assigns positive mass to the atom of the second through its center. -/
theorem SubordinateMod.cross_positive (ha : SubordinateMod μ f t a)
    (hb : SubordinateMod μ f t b) (hi : Continuous f.symm) (_ht : 0 < t)
    (hma : Measurable a) (hmb : Measurable b) :
    ∀ᵐ x ∂μ, 0 < (weight μ a b x).toReal := by
  obtain ⟨A, _, hA, ha'⟩ := ha
  obtain ⟨B', _, hB, hb'⟩ := hb
  let K := (condExpKernel μ (mY.comap a)).comap id (measurable_id'' hma.comap_le)
  have hk : K ∘ₘ μ = μ := bind_law_eq μ hma
  suffices hh : ∀ᵐ y ∂(K ∘ₘ μ), 0 < (weight μ a b y).toReal by rwa [hk] at hh
  refine Measure.ae_comp_of_ae_ae
    (measurableSet_lt measurable_const (measurable_weight μ hma hmb).ennreal_toReal) ?_
  filter_upwards [ha', ae_same_label (μ := μ) hma,
    ae_ae_condExpKernel hma.comap_le hA, ae_ae_condExpKernel hma.comap_le hB,
    ae_ae_condExpKernel hma.comap_le hb'] with x hx hs hAx hBx hinner
  change ∀ᵐ y ∂law μ a x, 0 < (weight μ a b y).toReal
  filter_upwards [hs, hAx, hinner, ae_tube_pos_on_fastLeaf hi (law μ a x) x t]
    with y he hy hy' hp
  obtain ⟨r, hr, hsub⟩ := hy'.2
  have hin : Tube f t r y ≤ᵐ[law μ a x] {z | b z = b y} := by
    filter_upwards [hBx] with z hz using fun h => hsub ⟨h, hz⟩
  unfold weight
  rw [law_eq_of_label_eq (μ := μ) he]
  exact ENNReal.toReal_pos ((hp (hx.1 y hy he) r hr).trans_le (measure_mono_ae hin)).ne'
    (measure_ne_top _ _)

end InvariantGraphs
