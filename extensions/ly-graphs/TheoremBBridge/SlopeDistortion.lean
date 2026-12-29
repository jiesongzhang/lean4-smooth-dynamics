import TheoremBBridge.SlopeArc

/-!
# Uniform distortion over arbitrary backward segments

The logarithmic one-step loss is charged against the decrease of a
potential proportional to the absolute value of the arc parameter.
The estimate holds for every initial and final index.
-/

open Filter Set InvariantGraphs

namespace LedrappierYoung.StrongArc.ArcMap

noncomputable section

variable {X : Type} [MetricSpace X] {f : X ≃ X} {x : X} {arc : X → ℝ → X}
    {t s : ℝ} {u v : X → ℝ} {U V : ℕ → ℝ}

variable (C : ArcMap f arc t u)

def potential (s : ℝ) := Real.exp (C.H / (1 - Real.exp (-t)) * |s|)

theorem potential_pos (s : ℝ) : 0 < C.potential s := Real.exp_pos _

theorem potential_one (s : ℝ) : 1 ≤ C.potential s :=
  Real.one_le_exp_iff.mpr (mul_nonneg (div_nonneg C.hH (sub_nonneg.mpr C.contraction.le))
    (abs_nonneg _))

theorem potential_le (hs : |s| ≤ C.r) : C.potential s ≤ C.potential C.r :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hs.trans (le_abs_self _))
    (div_nonneg C.hH (sub_nonneg.mpr C.contraction.le)))

theorem potential_step (x : X) (hs : |s| ≤ C.r) :
    Real.exp (C.H * |s|) * C.potential (C.back x s) ≤ C.potential s := by
  let q := Real.exp (-t)
  have hp : 0 < 1-q := sub_pos.mpr C.contraction
  rw [potential, potential, ← Real.exp_add, Real.exp_le_exp]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left (C.back_le x hs)
    (div_nonneg C.hH hp.le))).trans_eq ?_
  change C.H * |s| + C.H / (1-q) * (q*|s|) = C.H / (1-q) * |s|
  field_simp
  ring

theorem pull_estimate (P : Products f x u v U V) (i n : ℕ) (hs : |s| ≤ C.r) :
    U (i+n) * |C.pull (f^[i] x) n s| ≤ U i * |s| * C.potential s ∧
      U i * |s| ≤ U (i+n) * |C.pull (f^[i] x) n s| * C.potential s := by
  have hi := P.fast_pos i
  induction n generalizing s with
  | zero =>
    have h := le_mul_of_one_le_right (mul_nonneg hi.le (abs_nonneg s)) (C.potential_one s)
    exact ⟨h, h⟩
  | succ n ih =>
    let y := f^[n+1] (f^[i] x)
    let z := C.back y s
    have hpre : f.symm y = f^[i+n] x := by
      dsimp only [y]
      rw [Function.iterate_succ_apply', Equiv.symm_apply_apply, add_comm i n,
        Function.iterate_add_apply]
    have hj := P.fast_pos (i+n)
    have hh := C.distortion y s hs
    rw [hpre] at hh
    have hpot := C.potential_step y hs
    have hz := C.potential_pos z
    have hu : 0 < u (f^[i+n] x) := zero_lt_one.trans_le (P.expanding _)
    have he := Real.exp_pos (C.H * |s|)
    obtain ⟨h₁,h₂⟩ := ih (C.back_small y hs)
    rw [Nat.add_succ, P.fast_succ, pull, Function.comp_apply]
    let a := |C.pull (f^[i] x) n z|
    have ha : 0 ≤ a := abs_nonneg _
    constructor
    · calc
        U (i+n) * u (f^[i+n] x) * a =
            u (f^[i+n] x) * (U (i+n) * a) := by ring
        _ ≤ u (f^[i+n] x) * (U i * |z| * C.potential z) :=
            mul_le_mul_of_nonneg_left h₁ hu.le
        _ = U i * (u (f^[i+n] x) * |z|) * C.potential z := by ring
        _ ≤ U i * (Real.exp (C.H * |s|) * |s|) * C.potential z :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh.1 hi.le) hz.le
        _ = U i * |s| * (Real.exp (C.H * |s|) * C.potential z) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hpot (mul_nonneg hi.le (abs_nonneg s))
    · calc
        U i * |s| ≤ U i * (Real.exp (C.H * |s|) * (u (f^[i+n] x) * |z|)) :=
            mul_le_mul_of_nonneg_left hh.2 hi.le
        _ = Real.exp (C.H * |s|) * u (f^[i+n] x) * (U i * |z|) := by ring
        _ ≤ Real.exp (C.H * |s|) * u (f^[i+n] x) * (U (i+n) * a * C.potential z) :=
            mul_le_mul_of_nonneg_left h₂ (mul_nonneg he.le hu.le)
        _ = U (i+n) * u (f^[i+n] x) * a * (Real.exp (C.H * |s|) * C.potential z) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hpot
            (mul_nonneg (mul_nonneg hj.le hu.le) ha)

/-- Uniform conversion between the terminal and pulled-back parameters. -/
theorem pull_bounds (P : Products f x u v U V) (n : ℕ) (hs : |s| ≤ C.r) :
    U n * |C.pull x n s| ≤ |s| * C.potential C.r ∧
    |s| ≤ U n * |C.pull x n s| * C.potential C.r := by
  have he := C.pull_estimate P 0 n hs
  rw [zero_add, P.fast_zero, one_mul, Function.iterate_zero_apply] at he
  exact ⟨he.1.trans (mul_le_mul_of_nonneg_left (C.potential_le hs) (abs_nonneg _)),
    he.2.trans (mul_le_mul_of_nonneg_left (C.potential_le hs)
      (mul_nonneg (P.fast_pos n).le (abs_nonneg _)))⟩

theorem orbit_dist (P : Products f x u v U V) {i n : ℕ} (hi : i ≤ n) (hs : |s| ≤ C.r) :
    dist (f^[i] x) (f^[i] (f.symm^[n] (arc (f^[n] x) s))) ≤
      C.B * C.potential C.r * |s| * (U i / U n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  have hh : f^[i] (f.symm^[i+k] (arc (f^[i+k] x) s)) =
      arc (f^[i] x) (C.pull (f^[i] x) k s) := by
    have hl : Function.LeftInverse (⇑f) (⇑f.symm) := f.apply_symm_apply
    rw [Function.iterate_add_apply, hl.iterate i _, add_comm i k, Function.iterate_add_apply]
    exact C.pull_arc (f^[i] x) k hs
  have hb := (C.pull_estimate P i k hs).1.trans (mul_le_mul_of_nonneg_left
    (C.potential_le hs) (mul_nonneg (P.fast_pos i).le (abs_nonneg _)))
  have hd := C.lip (f^[i] x) 0 _ (by simpa using C.hr.le) (C.pull_small (f^[i] x) k hs)
  rw [C.origin, Real.dist_eq, zero_sub, abs_neg] at hd
  rw [hh]
  refine hd.trans ?_
  rw [← mul_div_assoc, le_div_iff₀ (P.fast_pos _)]
  exact (show _ = C.B * (U (i+k) * |C.pull (f^[i] x) k s|) by ring).trans_le
    ((mul_le_mul_of_nonneg_left hb C.pos.le).trans_eq (by ring))

end

end LedrappierYoung.StrongArc.ArcMap
