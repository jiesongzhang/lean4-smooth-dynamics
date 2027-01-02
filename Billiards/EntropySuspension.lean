module

public import Billiards.EntropyShadow

/-!
# Entropy of a continuous suspension over a base with cubic records

The argument uses only finite covers. First choose a time p so that
one timing color costs less than the allotted rate per unit time.
Increase the number of base returns between samples to a cube w³ such
that p units of time fit. The resolution of the base cover can now be
fixed, so the cost of its records is negligible over many samples.
-/

@[expose] public section

namespace Billiards.Entropy.RoofData

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  {F : X → X} {K : Set X} {G : Y → Y}
  (R : RoofData F K G)

theorem choose_period (N : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ p : ℕ, 0 < p ∧ Real.log (↑(N+1 : ℕ) : ℝ) < r / 2 * p := by
  obtain ⟨p, hp⟩ := exists_nat_gt (max 0 (Real.log (↑(N+1 : ℕ) : ℝ) / (r / 2)))
  have pos : (0 : ℝ) < p := (le_max_left _ _).trans_lt hp
  refine ⟨p, by exact_mod_cast pos, ?_⟩
  rw [mul_comm]
  exact (div_lt_iff₀ (by positivity : 0 < r / 2)).mp ((le_max_right _ _).trans_lt hp)

theorem choose_stride (p : ℕ) :
    ∃ w : ℕ, 0 < w ∧ R.upper + p ≤ (↑(w^3 : ℕ) : ℝ) * R.lower := by
  obtain ⟨w, hw⟩ := exists_nat_gt (max 1 ((R.upper + p) / R.lower))
  have hw' : (1 : ℝ) < w := (le_max_left _ _).trans_lt hw
  have pos : (0 : ℝ) < w := by linarith
  refine ⟨w, by exact_mod_cast pos, ?_⟩
  rw [Nat.cast_pow]
  apply le_trans ((div_lt_iff₀ R.positive).mp ((le_max_right _ _).trans_lt hw)).le
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ hw'.le (by decide)) R.positive.le

theorem horizon_mul (hne : K.Nonempty) {p q k : ℕ} (hk : 0 < k)
    (h : R.upper + p ≤ (q : ℝ) * R.lower) :
    R.upper + (↑(p*k : ℕ) : ℝ) ≤ (↑(q*k : ℕ) : ℝ) * R.lower := by
  obtain ⟨x, hx⟩ := hne
  have upper : 0 ≤ R.upper := R.positive.le.trans ((R.lo _ hx).trans (R.hi _ hx))
  have h₁ := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) k)
  have h₂ : R.upper ≤ R.upper * k :=
    le_mul_of_one_le_right upper (by exact_mod_cast (show 1 ≤ k from hk))
  rw [Nat.cast_mul, Nat.cast_mul]
  linarith

theorem record_cost {r : ℝ} (hr : 0 < r) {N p w B : ℕ}
    (hp : 0 < p) (hb : 1 ≤ B)
    (hcost : Real.log (↑(N+1 : ℕ) : ℝ) < r / 2 * p) :
    ∃ m : ℕ, 0 < m ∧
      Real.log (↑(B^(w*m) * (N+1)^(m^3) : ℕ) : ℝ) / (↑(p*m^3 : ℕ) : ℝ) < r := by
  have hB : 0 < B := hb
  obtain ⟨m, hm, small⟩ := choose_cube_length (B^w) (by positivity : 0 < r / 2 * p)
  refine ⟨m, hm, ?_⟩
  have hm' : (0 : ℝ) < ↑(m^3 : ℕ) := by positivity
  have h₁ := (div_lt_iff₀ hm').mp small
  have h₂ := mul_lt_mul_of_pos_left hcost hm'
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < ↑(p*m^3 : ℕ)),
    pow_mul B w m, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow (B^w) m,
    Nat.cast_pow (N+1) (m^3), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow]
  linarith

/-- Arbitrarily low exponential rates of orbit records for the time-one map. -/
theorem small_rates (compact : IsCompact K) (hne : K.Nonempty)
    (H : CubeBound F K) : SmallRates G R.region := by
  intro ε hε r hr
  obtain ⟨η, hη, control⟩ := R.chart_control compact hε
  obtain ⟨N, hN⟩ := exists_nat_gt (max R.upper η / (η / 2))
  have period := ((div_lt_iff₀ (by positivity : 0 < η / 2)).mp hN).le
  obtain ⟨p, hp, cost⟩ := choose_period N hr
  obtain ⟨w, hw, stride⟩ := R.choose_stride p
  have hq := pow_pos hw 3
  obtain ⟨δ, hδ, res⟩ := R.resolution compact hη hq
  obtain ⟨B, hB, records⟩ := H δ hδ
  obtain ⟨m, hm, small⟩ := record_cost (w := w) hr hp hB cost
  have horizon := R.horizon_mul hne (pow_pos hm 3) stride
  have hwrec := records (w*m) (Nat.mul_pos hw hm)
  rw [mul_pow w m 3] at hwrec
  exact ⟨p*m^3, _, by positivity, R.lift_records hη hq control res period horizon hwrec, small⟩

/-- The time-one map on the suspended region has zero topological entropy. -/
theorem zero_entropy (compact : IsCompact K) (hne : K.Nonempty) (H : CubeBound F K) :
    Dynamics.coverEntropy G R.region = 0 :=
  (R.small_rates compact hne H).zero_entropy (R.nonempty hne) R.invariant_region

end Billiards.Entropy.RoofData
