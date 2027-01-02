module

public import Billiards.EntropyTiming

/-!
# Suspensions with a strictly positive continuous flight time

The time-one map is specified by how it acts in the flow chart. The chart
is defined for all real times so that a shadowing orbit can be compared
across a collision. The set being studied is represented by times between
zero and the roof. We do not assume the entire ambient space is compact.
-/

@[expose] public section

namespace Billiards.Entropy

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

structure RoofData (F : X → X) (K : Set X) (G : Y → Y) where
  invariant : Set.MapsTo F K K
  roof : X → ℝ
  lower : ℝ
  upper : ℝ
  positive : 0 < lower
  lo : ∀ x ∈ K, lower ≤ roof x
  hi : ∀ x ∈ K, roof x ≤ upper
  chart : X → ℝ → Y
  step : ∀ x ∈ K, ∀ t, G (chart x t) = chart x (t + 1)
  glue : ∀ x ∈ K, ∀ t, chart x (roof x + t) = chart (F x) t
  time_cont : ContinuousOn roof K
  chart_cont : ContinuousOn (fun z : X × ℝ => chart z.1 z.2)
    (K ×ˢ Set.Icc (-1) (upper + 1))

namespace RoofData

variable {F : X → X} {K : Set X} {G : Y → Y}
  (R : RoofData F K G) {x y : X}

def region : Set Y :=
  {z | ∃ x ∈ K, ∃ t ∈ Set.Icc 0 (R.roof x), z = R.chart x t}

theorem nonempty (hne : K.Nonempty) : R.region.Nonempty := by
  obtain ⟨x, hx⟩ := hne
  exact ⟨R.chart x 0, x, hx, 0, ⟨le_rfl, R.positive.le.trans (R.lo x hx)⟩, rfl⟩

/-- Sums of flight times at consecutive returns. -/
def elapsed (x : X) (i : ℕ) : ℝ := ∑ j ∈ Finset.range i, R.roof (F^[j] x)

@[simp] theorem elapsed_zero (x : X) : R.elapsed x 0 = 0 := by simp [elapsed]

theorem elapsed_succ (x : X) (i : ℕ) :
    R.elapsed x (i+1) = R.elapsed x i + R.roof (F^[i] x) := by
  rw [elapsed, elapsed, Finset.sum_range_succ]

theorem elapsed_lower (hx : x ∈ K) (i : ℕ) :
    i * R.lower ≤ R.elapsed x i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [elapsed_succ, Nat.cast_succ, add_mul, one_mul]
    exact add_le_add ih (R.lo _ (R.invariant.iterate i hx))

theorem in_flight (x : X) (t : ℝ) (ht : 0 ≤ t)
    {m : ℕ} (hm : t < R.elapsed x m) :
    ∃ i < m, R.elapsed x i ≤ t ∧ t < R.elapsed x (i+1) := by
  induction m with
  | zero => exact (not_lt_of_ge ht (by simpa using hm : t < 0)).elim
  | succ m ih =>
    by_cases h : t < R.elapsed x m
    · obtain ⟨i, hi, h'⟩ := ih h
      exact ⟨i, by omega, h'⟩
    · exact ⟨m, Nat.lt_succ_self _, le_of_not_gt h, hm⟩

theorem chart_shift (hx : x ∈ K) (t : ℝ) (i : ℕ) :
    R.chart x t = R.chart (F^[i] x) (t - R.elapsed x i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [ih, elapsed_succ, Function.iterate_succ_apply',
      ← R.glue _ (R.invariant.iterate i hx)]
    congr 1
    ring

theorem step_iterate (hx : x ∈ K) (t : ℝ) (i : ℕ) :
    G^[i] (R.chart x t) = R.chart x (t + i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, R.step x hx, Nat.cast_succ, add_assoc]

theorem invariant_region : Set.MapsTo G R.region R.region := by
  rintro z ⟨x, hx, t, ht, rfl⟩
  have pos : 0 ≤ t + 1 := by linarith [ht.1]
  obtain ⟨m, hm⟩ := exists_nat_gt ((t + 1) / R.lower)
  obtain ⟨i, _, h₁, h₂⟩ := R.in_flight x (t + 1) pos
    (((div_lt_iff₀ R.positive).mp hm).trans_le (R.elapsed_lower hx m))
  rw [R.elapsed_succ] at h₂
  refine ⟨F^[i] x, R.invariant.iterate i hx, t + 1 - R.elapsed x i,
    ⟨by linarith, by linarith⟩, ?_⟩
  rw [R.step x hx]
  exact R.chart_shift hx _ i

/-- The shift by upper keeps the initial arrival nonnegative for every
phase. Only differences of these times enter the shadowing argument. -/
def arrival (x : X) (t : ℝ) (i : ℕ) : ℝ := R.upper - t + R.elapsed x i

theorem arrival_nonneg (hx : x ∈ K) {t : ℝ} (ht : t ≤ R.upper) (i : ℕ) :
    0 ≤ R.arrival x t i :=
  add_nonneg (sub_nonneg.mpr ht)
    ((mul_nonneg (Nat.cast_nonneg i) R.positive.le).trans (R.elapsed_lower hx i))

theorem arrival_step (x : X) (t : ℝ) (i : ℕ) :
    R.arrival x t (i+1) - R.arrival x t i = R.roof (F^[i] x) := by
  rw [arrival, arrival, elapsed_succ]
  ring

end RoofData
end Billiards.Entropy
