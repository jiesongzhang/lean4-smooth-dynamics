import PesinBridge.GapSequence

/-!
# Realizing a nonautonomous sequence in Lyapunov charts

The integer coordinate keeps the chart domains in disjoint open slices.
The regular set consists of the marked origins at all times. The Dirac
measure only witnesses that this set has full measure. No invariance of
that measure is asserted or used in the chart estimates.
-/

open Set Metric MeasureTheory
open RenormalisationCLT.Pesin.Maldonado

noncomputable section

namespace SmoothDynamics.Pesin.GapSequence

variable {du ds : ℕ} {a b K δ lam : ℝ} (S : GapSequence du ds a b K δ)

/-- The skew product of the chart maps over translation by one. -/
def shift : (ℤ × Coord du ds) ≃ₜ (ℤ × Coord du ds) where
  toFun x := (x.1 + 1, S.F x.1 x.2)
  invFun x := (x.1 - 1, (S.F (x.1 - 1)).symm x.2)
  left_inv := by rintro ⟨i, p⟩; simp
  right_inv := by rintro ⟨i, p⟩; simp
  continuous_toFun := continuous_prod_of_discrete_left.mpr fun i =>
    (continuous_const (y := i + 1)).prodMk (S.F i).continuous
  continuous_invFun := continuous_prod_of_discrete_left.mpr fun i =>
    (continuous_const (y := i - 1)).prodMk (S.F (i - 1)).symm.continuous

theorem shift_iterate_zero (i : ℤ) (n : ℕ) : S.shift^[n] (i, 0) = (i + n, 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    change (i + n + 1, S.F (i + n) 0) = _
    rw [S.zero, Nat.cast_succ, add_assoc]

theorem shift_symm_iterate_zero (i : ℤ) (n : ℕ) :
    S.shift.symm^[n] (i, 0) = (i - n, 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    change (i - n - 1, (S.F (i - n - 1)).symm 0) = _
    have h (j : ℤ) : (S.F j).symm 0 = 0 :=
      (S.F j).injective (by rw [Homeomorph.apply_symm_apply, S.zero])
    rw [h, Nat.cast_succ, sub_sub]

/-- The chart for the time slice indexed by i. -/
def slice (i : ℤ) : OpenPartialHomeomorph (Coord du ds) (ℤ × Coord du ds) where
  toFun p := (i, p)
  invFun := Prod.snd
  source := univ
  target := Prod.fst ⁻¹' {i}
  map_source' := fun _ _ => rfl
  map_target' := fun _ _ => mem_univ _
  left_inv' := fun _ _ => rfl
  right_inv' := fun _ h => Prod.ext (Eq.symm (show _ = i from h)) rfl
  open_source := isOpen_univ
  open_target := (isOpen_discrete _).preimage continuous_fst
  continuousOn_toFun := (continuous_const.prodMk continuous_id).continuousOn
  continuousOn_invFun := continuous_snd.continuousOn

theorem dist_slice (i : ℤ) (p q : Coord du ds) :
    dist (slice i p) (slice i q) = dist p q := by
  change dist (i,p) (i,q) = _
  rw [Prod.dist_eq]
  simp

set_option maxHeartbeats 800000 in
/-- A sequence whose slow directions are nonexpanding fits the
Lyapunov chart hypotheses with constant chart radius. -/
def charts (ha : lam ≤ a) (hb : b ≤ 0) :
    LyapunovCharts S.shift (Measure.dirac (0, 0)) lam δ du ds where
  α₂ := S.β
  α₂_pos := S.β_pos
  α₂_le_one := S.β_le
  K := K
  one_le_K := S.K_one
  reg := Prod.snd ⁻¹' {0}
  measurableSet_reg := (measurableSet_singleton _).preimage measurable_snd
  measure_reg_compl := by rw [Measure.dirac_apply, indicator_of_notMem (by simp)]
  apply_mem_reg_iff x := by
    change S.F x.1 x.2 = 0 ↔ x.2 = 0
    exact ⟨fun h => (S.F x.1).injective (h.trans (S.zero x.1).symm),
      fun h => h ▸ S.zero x.1⟩
  rad := fun _ => 1
  measurable_rad := measurable_const
  rad_pos := fun _ _ => zero_lt_one
  rad_le_one := fun _ => le_rfl
  rad_apply_le := by intro _ _; rw [mul_one]; exact Real.one_le_exp S.δ_pos.le
  le_rad_apply := by
    intro _ _
    rw [mul_one]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr S.δ_pos.le)
  chart x := slice x.1
  chart_zero x hx := Prod.ext rfl (Eq.symm (show x.2 = 0 from hx))
  ball_subset_source := fun _ _ => subset_univ _
  dist_chart_le x _ p _ q _ := by rw [dist_slice, inv_one, one_mul]
  dist_le_chart x _ p _ q _ := by rw [dist_slice, inv_one, one_mul]
  fext x := S.F x.1
  contDiff_fext x := S.smooth x.1
  contDiff_fext_symm x := S.inverse x.1
  fext_zero x := S.zero x.1
  chart_fext := fun _ _ _ _ => ⟨mem_univ _, rfl⟩
  chart_fext_symm x _ p _ := by
    refine ⟨mem_univ _, ?_⟩
    change (x.1, (S.F x.1).symm p) = (x.1 + 1 - 1, (S.F (x.1 + 1 - 1)).symm p)
    rw [add_sub_cancel_right]
  lin x := fderiv ℝ (S.F x.1) 0
  fderiv_fext_zero := fun _ => rfl
  lin_inl_snd x u := (S.fast x.1 u).1
  lin_inr_fst x v := (S.slow x.1 v).1
  norm_lin_le x _ := S.norm x.1
  norm_fderiv_symm_le x _ := S.norm_inv x.1
  lin_expand x _ u := (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr ((sub_le_self lam S.δ_pos.le).trans ha)) (norm_nonneg u)).trans
      (S.fast x.1 u).2
  lin_contract x _ v := (S.slow x.1 v).2.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (hb.trans S.δ_pos.le)) (norm_nonneg v))
  lipschitz_pert x _ := S.lip x.1
  lipschitz_pert_symm x _ := S.lip_inv x.1
  holder_fderiv x _ := S.holder x.1
  changeCoord := by
    refine ⟨1, zero_lt_one, fun τ _ => ⟨0, ?_⟩⟩
    intro p _ q _ _ _ _ z _
    change ‖fderiv ℝ (id : Coord du ds → Coord du ds) z -
      ContinuousLinearMap.id ℝ (Coord du ds)‖ ≤ _
    rw [fderiv_id, sub_self, norm_zero, zero_mul]

theorem charts_reg (ha : lam ≤ a) (hb : b ≤ 0) (i : ℤ) :
    (i, 0) ∈ (S.charts ha hb).reg := rfl

end SmoothDynamics.Pesin.GapSequence
