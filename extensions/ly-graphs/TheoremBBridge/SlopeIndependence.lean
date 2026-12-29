import TheoremBBridge.SlopeAngle

/-!
# Pointwise domination implies independence

Normalize each image to a unit column at the next point. In any
linear relation the fast coefficient is at most a geometric factor
times the other two. The two remaining coefficients vanish using
just one more step and the strict gap between those columns.
-/

open Filter InvariantGraphs.CenterProjective InvariantGraphs.ExampleProjective
open scoped Topology

namespace LedrappierYoung.StrongArc

noncomputable section

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The order in the slope plane is slow, fast, with the center
as the last (homogeneous) coordinate. -/
def columns (p : Fin 3 → W) : H →ₗ[ℝ] W where
  toFun w := w.1.1 • p 0 + w.2 • p 1 + w.1.2 • p 2
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, add_smul]
    abel
  map_smul' a x := by
    simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_add, smul_smul, smul_eq_mul]

theorem columns_axis (p : Fin 3 → W) (i : Fin 3) : columns p (axis i) = p i := by
  fin_cases i <;> simp [columns, axis]

theorem columns_bound {p : Fin 3 → W} (h : ∀ i, ‖p i‖ = 1) (w : H) :
    ‖columns p w‖ ≤ 3 * ‖w‖ := by
  have hb := Axes.components w
  change ‖w.1.1 • p 0 + w.2 • p 1 + w.1.2 • p 2‖ ≤ _
  refine (norm_add_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
  simp only [norm_smul, h, mul_one, Real.norm_eq_abs]
  linarith only [hb.1, hb.2.1, hb.2.2]

variable {X : Type} {f : X → X} {A : X → W →L[ℝ] W}
    {U : X → (Fin 3 → W) → Prop} {d : X → Fin 3 → ℝ} {q : ℝ}

/-- A family of unit columns, closed under normalization of images. -/
structure OrderedColumns (f : X → X) (A : X → W →L[ℝ] W)
    (U : X → (Fin 3 → W) → Prop) (d : X → Fin 3 → ℝ) (q : ℝ) : Prop where
  unit : ∀ x p, U x p → ∀ i, ‖p i‖ = 1
  step : ∀ x p, U x p → ∃ p', U (f x) p' ∧ ∀ i, A x (p i) = d x i • p' i
  positive : ∀ x i, 0 < d x i
  slow : ∀ x, d x 0 < d x 1
  fast : ∀ x, d x 1 ≤ q * d x 2
  hq : 0 ≤ q
  hq' : q < 1

namespace OrderedColumns

variable (P : OrderedColumns f A U d q) {x : X} {p : Fin 3 → W} {a b c : ℝ}

include P in
theorem estimate (hp : U x p) (he : a • p 0 + b • p 1 + c • p 2 = 0) (n : ℕ) :
    |c| ≤ q^n * (|a| + |b|) := by
  induction n generalizing x p a b c with
  | zero =>
    have hh := eq_neg_of_add_eq_zero_left he
    have h := norm_add_le (a • p 0) (b • p 1)
    rw [hh, norm_neg] at h
    simpa only [norm_smul, P.unit x p hp, Real.norm_eq_abs, mul_one, pow_zero, one_mul] using h
  | succ n ih =>
    obtain ⟨p', hp', hstep⟩ := P.step x p hp
    have h := DFunLike.congr_arg (A x) he
    simp only [map_zero, map_add, map_smul, hstep, smul_smul] at h
    have hh := ih hp' h
    simp only [abs_mul, abs_of_pos (P.positive x _)] at hh
    apply le_of_mul_le_mul_right _ (P.positive x 2)
    refine hh.trans ?_
    have ha := mul_le_mul_of_nonneg_left ((P.slow x).le.trans (P.fast x)) (abs_nonneg a)
    have hb := mul_le_mul_of_nonneg_left (P.fast x) (abs_nonneg b)
    exact (mul_le_mul_of_nonneg_left (add_le_add ha hb) (pow_nonneg P.hq n)).trans_eq
      (by rw [pow_succ]; ring)
include P in
theorem independent (hp : U x p) (he : a • p 0 + b • p 1 + c • p 2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one P.hq P.hq').mul_const (|a| + |b|)
  rw [zero_mul] at ht
  have hc := abs_nonpos_iff.mp (ge_of_tendsto ht (.of_forall (P.estimate hp he)))
  rw [hc, zero_smul, add_zero] at he
  have he' := eq_neg_of_add_eq_zero_left he
  obtain ⟨p', hp', hstep⟩ := P.step x p hp
  have hf := congrArg (fun w => ‖A x w‖) he'
  have hg := congrArg norm he'
  simp only [map_neg, map_smul, norm_neg, hstep, norm_smul, P.unit x p hp, P.unit _ _ hp',
    Real.norm_eq_abs, mul_one, abs_of_pos (P.positive x _)] at hf hg
  rw [hg] at hf
  have hb : |b| = 0 := (mul_eq_mul_left_iff.mp hf).resolve_left (P.slow x).ne
  exact ⟨abs_eq_zero.mp (hg.trans hb),abs_eq_zero.mp hb,hc⟩

include P in
theorem injective (hp : U x p) : Function.Injective (columns p) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨⟨a,c⟩,b⟩ he
  obtain ⟨rfl,rfl,rfl⟩ := P.independent (a := a) (b := b) (c := c) hp he
  rfl

end OrderedColumns

end

end LedrappierYoung.StrongArc
