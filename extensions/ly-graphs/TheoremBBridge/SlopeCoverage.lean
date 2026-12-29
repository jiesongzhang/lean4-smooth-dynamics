import TheoremBBridge.SlopeDistortion

/-!
# Lifting small intrinsic balls to the terminal arc

The inverse coordinate is continuous and injective on the whole
parameter interval. Both endpoints stay far enough from zero by the
lower distortion estimate. This proves coverage in either orientation.
-/

open Set InvariantGraphs

namespace LedrappierYoung.StrongArc.ArcMap

noncomputable section

theorem interval_cover {g : ℝ → ℝ} {r z : ℝ} (hr : 0 < r)
    (hc : ContinuousOn g (Icc (-r) r)) (hi : InjOn g (Icc (-r) r)) (hg : g 0 = 0)
    (hl : |z| ≤ |g (-r)|) (hu : |z| ≤ |g r|) :
    ∃ s, |s| ≤ r ∧ g s = z := by
  have hr' : -r < 0 := neg_neg_of_pos hr
  have h := hr'.le.trans hr.le
  have h₀ : (0 : ℝ) ∈ Icc (-r) r := ⟨hr'.le, hr.le⟩
  suffices hz : z ∈ g '' Icc (-r) r by
    obtain ⟨s, hs, he⟩ := hz
    exact ⟨s, abs_le.mpr hs, he⟩
  rcases hc.strictMonoOn_of_injOn_Icc' h hi with hm | hm
  · have h₁ := hm (left_mem_Icc.mpr h) h₀ hr'
    have h₂ := hm h₀ (right_mem_Icc.mpr h) hr
    rw [hg] at h₁ h₂
    rw [abs_of_neg h₁] at hl
    rw [abs_of_pos h₂] at hu
    exact intermediate_value_Icc h hc
      ⟨by simpa using (abs_le.mp hl).1, (abs_le.mp hu).2⟩
  · have h₁ := hm (left_mem_Icc.mpr h) h₀ hr'
    have h₂ := hm h₀ (right_mem_Icc.mpr h) hr
    rw [hg] at h₁ h₂
    rw [abs_of_pos h₁] at hl
    rw [abs_of_neg h₂] at hu
    exact intermediate_value_Icc' h hc
      ⟨by simpa using (abs_le.mp hu).1, (abs_le.mp hl).2⟩

variable {X : Type} [MetricSpace X] {f : X ≃ X} {x y : X} {arc : X → ℝ → X}
    {t s r z : ℝ} {u v : X → ℝ} {U V : ℕ → ℝ}

variable (C : ArcMap f arc t u)

theorem terminal (P : Products f x u v U V) (n : ℕ) (hz : U n * |z| * C.potential C.r ≤ C.r) :
    ∃ s, |s| ≤ C.r ∧ C.pull x n s = z ∧ |s| ≤ U n * |z| * C.potential C.r := by
  have hbound (a : ℝ) (ha : |a| = C.r) : |z| ≤ |C.pull x n a| := by
    have h := hz.trans (ha.ge.trans (C.pull_bounds P n ha.le).2)
    exact le_of_mul_le_mul_left
      (le_of_mul_le_mul_right h (C.potential_pos _)) (P.fast_pos n)
  obtain ⟨s, hs, h⟩ := interval_cover C.hr (C.pull_cont x n) (C.pull_inj x n)
    (C.pull_zero x n) (hbound _ (by rw [abs_neg, abs_of_pos C.hr]))
    (hbound _ (abs_of_pos C.hr))
  exact ⟨s, hs, h, h ▸ (C.pull_bounds P n hs).2⟩

/-- The square accounts for converting from a parameter to metric
distance and back, and for the two distortion comparisons. -/
def factor := (C.B * C.potential C.r)^2

theorem first_le : 1 ≤ C.B * C.potential C.r :=
  one_le_mul_of_one_le_of_one_le C.hB (C.potential_one _)

theorem factor_bound : C.B * C.potential C.r ≤ C.factor := by
  rw [factor, pow_two]
  exact le_mul_of_one_le_right (zero_le_one.trans C.first_le) C.first_le

theorem factor_one : 1 ≤ C.factor := C.first_le.trans C.factor_bound

theorem small_dist (P : Products f x u v U V) (n : ℕ) (hz : |z| ≤ C.B * r)
    (hy : arc x z = y) (hr : 0 < r) (hs : C.B * C.potential C.r * (r * U n) ≤ C.r) :
    (∀ i ≤ n, dist (f^[i] x) (f^[i] y) ≤ C.factor * r * U i) ∧
      ∀ i : ℕ, dist (f.symm^[i] x) (f.symm^[i] y) ≤ C.factor * r := by
  have hu := P.fast_pos n
  have hd := C.potential_pos C.r
  have hb : U n * |z| * C.potential C.r ≤ C.B * C.potential C.r * (r * U n) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz hu.le) hd.le).trans_eq (by ring)
  obtain ⟨s, hsr, he, hsz⟩ := C.terminal P n (hb.trans hs)
  have hpre : f.symm^[n] (arc (f^[n] x) s) = y := by rw [C.pull_arc _ _ hsr, he, hy]
  constructor
  · intro i hi
    rw [← hpre]
    refine (C.orbit_dist P hi hsr).trans ?_
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hsz.trans hb)
      (zero_le_one.trans C.first_le)) (div_pos (P.fast_pos i) hu).le).trans_eq ?_
    unfold factor
    field_simp
  · intro i
    have hz' : |z| ≤ C.r := he ▸ C.pull_small _ _ hsr
    have hh := C.backward_dist x (s := 0) (by simpa using C.hr.le) hz' i
    rw [C.origin, hy, Real.dist_eq, zero_sub, abs_neg] at hh
    have hex : Real.exp (-t * i) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr C.ht.le) (Nat.cast_nonneg _))
    refine (hh.trans (mul_le_of_le_one_right (mul_nonneg C.pos.le (abs_nonneg _)) hex)).trans ?_
    refine (mul_le_mul_of_nonneg_left hz C.pos.le).trans ?_
    rw [← mul_assoc, ← pow_two]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ C.pos.le
      (le_mul_of_one_le_right C.pos.le (C.potential_one _)) 2) hr.le

theorem pull_dist (P : Products f x u v U V) (n : ℕ) (hs : |s| < r) (hr : r ≤ C.r) :
    let y := f.symm^[n] (arc (f^[n] x) s)
    y ∈ leafBall f t (C.factor * r / U n) x ∧
    ∀ i ≤ n, dist (f^[i] x) (f^[i] y) ≤ C.factor * |s| * (U i / U n) := by
  have hu := P.fast_pos n
  have hsr := hs.le.trans hr
  constructor
  · rw [C.pull_arc _ _ hsr]
    refine C.mem_ball _ (C.pull_small _ _ hsr) ((lt_div_iff₀ hu).mpr ?_)
    calc
      C.B * |C.pull x n s| * U n = C.B * (U n * |C.pull x n s|) := by ring
      _ ≤ C.B * (|s| * C.potential C.r) :=
        mul_le_mul_of_nonneg_left (C.pull_bounds P n hsr).1 C.pos.le
      _ = C.B * C.potential C.r * |s| := by ring
      _ ≤ C.factor * |s| := mul_le_mul_of_nonneg_right C.factor_bound (abs_nonneg _)
      _ < _ := mul_lt_mul_of_pos_left hs (one_pos.trans_le C.factor_one)
  · exact fun i hi => (C.orbit_dist P hi hsr).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right C.factor_bound (abs_nonneg _)) (div_pos (P.fast_pos i) hu).le)

end

end LedrappierYoung.StrongArc.ArcMap
