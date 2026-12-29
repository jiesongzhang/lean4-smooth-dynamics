import PesinBridge.Affine
import PesinBridge.Inverse
import PesinBridge.Nonlinear
import RenormalisationCLT.Pesin.Charts.AtlasBounds

/-!
# Local estimates in frames adapted to a spectral gap

We use the finite collared atlas of Castro. The dynamical estimates need
only radial metric comparisons at a single centre, and do not require
Hölder continuity of the choice of Lyapunov frames across centres.
-/

open Filter Metric Set Manifold Bundle MeasureTheory
open scoped ContDiff Manifold Topology NNReal
open RenormalisationCLT.Pesin RenormalisationCLT.PesinUnstable.Charts

namespace SmoothDynamics.Pesin.GapLinearData

private theorem finite_envelope {α : Type*} [Fintype α] [Nonempty α]
    (l h : α → ℝ) (hl : ∀ i, 0 < l i) :
    ∃ r > 0, ∃ B > 0, ∀ i, r ≤ l i ∧ h i ≤ B := by
  refine ⟨Finset.univ.inf' Finset.univ_nonempty l, ?_,
    max 1 (Finset.univ.sup' Finset.univ_nonempty h), zero_lt_one.trans_le (le_max_left _ _),
    fun i => ⟨Finset.inf'_le l (Finset.mem_univ i),
    (Finset.le_sup' h (Finset.mem_univ i)).trans (le_max_right _ _)⟩⟩
  change 0 < Finset.univ.inf' Finset.univ_nonempty l
  rw [Finset.lt_inf'_iff]
  exact fun i _ => hl i

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  [MeasurableSpace M] [BorelSpace M]
  {T : M ≃ₘ^1⟮I, I⟯ M} {μ : Measure M} {d du ds : ℕ} {σ a ε : ℝ}
  {C : CollaredTangentAtlas I μ} {J : E ≃L[ℝ] EuclideanSpace ℝ (Fin d)}
  (D : GapLinearData T.toHomeomorph.toMeasurableEquiv μ
    (C.coordinates.matrixDerivative J T) σ a ε du ds)

local notation "W" => EuclideanSpace ℝ (Fin du) × EuclideanSpace ℝ (Fin ds)

set_option maxHeartbeats 1300000 in
/-- Uniform domains and a single tempered constant for the two radial
inequalities and the Hölder bound, with no change of the nonlinear map. -/
theorem local_estimates [Nonempty M] {β : ℝ} (hT : IsC1PlusHolder I I β T)
    (hβ : 0 < β) (hβ1 : β ≤ 1) :
    ∃ s > 0, ∃ B > 0, ∀ x : D.data.reg, ∀ p ∈ closedBall (0 : W) s,
      p ∈ (D.chart x).source ∧
      (dist (D.chart x 0) (D.chart x p) ≤ B * D.data.K x * ‖p‖ ∧
        ‖p‖ ≤ B * D.data.K x * dist (D.chart x 0) (D.chart x p)) ∧
      (D.rep x p ∈ (D.chart (D.nextPoint x)).source ∧
        T (D.chart x p) = D.chart (D.nextPoint x) (D.rep x p)) ∧
      ContDiffAt ℝ 1 (D.rep x) p ∧
      ∀ q ∈ closedBall (0 : W) s,
        ‖fderiv ℝ (D.rep x) p - fderiv ℝ (D.rep x) q‖ ≤ B * D.data.K x * ‖p - q‖ ^ β := by
  classical
  have : Nonempty (Fin C.N) := ⟨C.pick (Classical.arbitrary M)⟩
  choose t ht ht' using fun i => exists_between (C.inner_lt_outer i)
  choose r hr hc using fun i => C.exists_inverseBounds i (ht i) (ht' i).le
  choose k hk hl using fun i => C.exists_lipschitzOn_collar i (ht' i)
  choose u hu A hA hU using fun i j => C.exists_chartRep_bounds hT hβ hβ1 i j
  obtain ⟨r₁, hr₁, k₁, hk₁, h₁⟩ := finite_envelope r k hr
  obtain ⟨r₂, hr₂, k₂, hk₂, h₂⟩ := finite_envelope
    (fun z : Fin C.N × Fin C.N => u z.1 z.2) (fun z => A z.1 z.2) (fun z => hu z.1 z.2)
  let N := ‖J.toContinuousLinearMap‖
  let Z := 2 * ‖J.symm.toContinuousLinearMap‖
  have hN : 0 ≤ N := norm_nonneg _
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  let R := min r₁ r₂
  have hrp : 0 < R := lt_min hr₁ hr₂
  let s := R / (Z + 1)
  have hsp : 0 < s := div_pos hrp (by positivity)
  have hsmall : Z * s < R := by
    have e : s * (Z + 1) = R := div_mul_cancel₀ _ (by positivity)
    linarith
  let B := max (C.coordinates.bound * Z) (max (N * k₁) (Real.exp ε * N * k₂ * Z ^ (1 + β)))
  refine ⟨s, hsp, max 1 B, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro x p hp
  let i := C.pick x
  let j := C.pick (T x)
  let e := extChartAt I (C.centre i)
  let g := chartRep I T (C.centre i) (C.centre j)
  let y (v : W) := D.coord x v + e x
  have hx : (x : M) ∈ closedBall (C.centre i) (C.inner i) := ball_subset_closedBall (C.pick_mem x)
  have hy (v : W) (hv : v ∈ closedBall 0 s) : dist (y v) (e x) ≤ Z * ‖v‖ ∧ dist (y v) (e x) < R := by
    have h : dist (y v) (e x) ≤ Z * ‖v‖ := by
      rw [dist_eq_norm]
      dsimp only [y]
      rw [add_sub_cancel_right]
      exact ((D.coord x).toContinuousLinearMap.le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (D.coord_bounds x).1 (norm_nonneg v))
    exact ⟨h, (h.trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hv) hZ)).trans_lt hsmall⟩
  let Q := closedBall (C.centre i) (C.outer i) ∩ T ⁻¹' closedBall (C.centre j) (C.outer j)
  have hq : (x : M) ∈ Q := ⟨closedBall_subset_closedBall (C.inner_lt_outer i).le hx,
    closedBall_subset_closedBall (C.inner_lt_outer j).le (ball_subset_closedBall (C.pick_mem (T x)))⟩
  have hloc (v : W) (hv : v ∈ closedBall 0 s) :
      y v ∈ cthickening (u i j) (e '' Q) :=
    closedBall_subset_cthickening (mem_image_of_mem e hq) _
      ((hy v hv).2.le.trans ((min_le_right _ _).trans (h₂ (i,j)).1))
  have hd (v : W) (hv : v ∈ closedBall 0 s) : ContDiffAt ℝ 1 g (y v) :=
    (contDiffOn_chartRep T.contMDiff _ _).contDiffAt ((isOpen_chartDom T.continuous _ _).mem_nhds
      ((hU i j).1 (hloc v hv)))
  obtain ⟨hsrc, hdest, hmap⟩ := affineRep_in_chart (Lx := D.coord x)
    (Ly := D.coord (D.nextPoint x)) (x := (x : M)) (v := p) ((hU i j).1 (hloc p hp))
  have hK := D.data.one_le_K x
  have hK' := zero_le_one.trans hK
  refine ⟨hsrc, ?_, ⟨hdest, hmap.symm⟩, ?_, ?_⟩
  · have hin : y p ∈ ball (e x) (r i) :=
      (hy p hp).2.trans_le ((min_le_left _ _).trans (h₁ i).1)
    obtain ⟨htr, hmt, hli⟩ := hc i x hx
    have hbase : e.symm (e x) = x := e.left_inv (C.mem_chart_source x)
    rw [D.chart_zero, dist_comm]
    change dist (e.symm (y p)) x ≤ _ ∧ ‖p‖ ≤ _ * dist (e.symm (y p)) x
    constructor
    · have hdist := hli _ hin _ (mem_ball_self (hr i))
      change dist (e.symm (y p)) (e.symm (e x)) ≤ C.coordinates.bound * dist (y p) (e x) at hdist
      rw [hbase] at hdist
      refine hdist.trans ((mul_le_mul_of_nonneg_left (hy p hp).1 C.coordinates.bound_pos.le).trans ?_)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        ((show C.coordinates.bound * Z ≤ max 1 B from
          (le_max_left _ _).trans (le_max_right _ _)).trans
            (le_mul_of_one_le_right (zero_le_one.trans (le_max_left _ _)) hK)) (norm_nonneg _)
    · have hdist := hl i x (closedBall_subset_closedBall (ht i).le hx) _ (ball_subset_closedBall (hmt hin))
      change dist (e (e.symm (y p))) (e x) ≤ k i * dist (e.symm (y p)) x at hdist
      rw [e.right_inv (htr hin), dist_eq_norm] at hdist
      dsimp only [y] at hdist
      rw [add_sub_cancel_right] at hdist
      have hb : N * k i ≤ max 1 B :=
        (mul_le_mul_of_nonneg_left (h₁ i).2 hN).trans
          (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
      calc
        ‖p‖ = ‖(D.coord x).symm (D.coord x p)‖ := by rw [ContinuousLinearEquiv.symm_apply_apply]
        _ ≤ D.data.K x * N * (k i * dist (e.symm (y p)) x) :=
          ((D.coord x).symm.toContinuousLinearMap.le_opNorm _).trans
            (mul_le_mul (D.coord_bounds x).2 hdist (norm_nonneg _) (mul_nonneg hK' hN))
        _ = N * k i * D.data.K x * dist (e.symm (y p)) x := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb hK') dist_nonneg
  · have ht₀ : ContDiffAt ℝ 1 y p := (D.coord x).contDiff.contDiffAt.add contDiffAt_const
    exact (D.coord (D.nextPoint x)).symm.contDiff.contDiffAt.comp p
      (((hd p hp).comp p ht₀).sub contDiffAt_const)
  · intro q hq'
    have h := norm_fderiv_affineRep_sub_le (x := (x : M)) (Lx := D.coord x)
      (Ly := D.coord (D.nextPoint x)) (p := p) (q := q) (hA i j) hβ.le
      ((hd p hp).differentiableAt one_ne_zero) ((hd q hq').differentiableAt one_ne_zero)
      ((hU i j).2.2 _ (hloc p hp) _ (hloc q hq'))
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _))
    have hnext : ‖(D.coord (D.nextPoint x)).symm.toContinuousLinearMap‖ ≤ Real.exp ε * D.data.K x * N :=
      (D.coord_bounds (D.nextPoint x)).2.trans (mul_le_mul_of_nonneg_right (D.data.K_apply_le x) hN)
    have hprod : Real.exp ε * N * k₂ * Z ^ (1 + β) ≤ max 1 B :=
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hprod hK')
    rw [show Real.exp ε * N * k₂ * Z ^ (1 + β) * D.data.K x =
      Real.exp ε * D.data.K x * N * k₂ * Z ^ (1 + β) by ring]
    exact mul_le_mul (mul_le_mul hnext (h₂ (i,j)).2 (hA i j) (by positivity))
      (Real.rpow_le_rpow (norm_nonneg _) (D.coord_bounds x).1 (by positivity))
      (by positivity) (by positivity)

variable [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

set_option maxHeartbeats 850000 in
/-- Pull the uniform estimates back to the full orbit of each regular point. -/
theorem exists_steps_center {β : ℝ} (hT : IsC1PlusHolder I I β T)
    (hβ : 0 < β) (hβ1 : β ≤ 1) (z : D.data.reg) :
    ∃ (x : ℤ → D.data.reg) (Φ : ℤ → OpenPartialHomeomorph W M),
      Φ 0 0 = (z : M) ∧ Nonempty (LocalSteps T.toHomeomorph.toEquiv
        (fun i => D.step (x i)) Φ β ε) ∧
      (∀ i, ∃ (c w : M) (J' : W ≃L[ℝ] E), Φ i = affineChart I c w J') ∧
      Φ 0 = D.chart z := by
  let : Nonempty M := ⟨z⟩
  let P : Equiv.Perm D.data.reg := {
    toFun := D.nextPoint
    invFun := fun y => ⟨T.symm y, (D.data.apply_mem_reg_iff (T.symm y)).mp (by
      change T (T.symm y) ∈ D.data.reg
      rw [T.apply_symm_apply]
      exact y.property)⟩
    left_inv := fun y => Subtype.ext (T.symm_apply_apply y)
    right_inv := fun y => Subtype.ext (T.apply_symm_apply y) }
  let x (i : ℤ) := (P ^ i) z
  have hn (i : ℤ) : x (i + 1) = D.nextPoint (x i) := by
    dsimp only [x]
    rw [add_comm, zpow_add, zpow_one]
    rfl
  have hp (i : ℤ) : x (i - 1) = P.symm (x i) := by
    dsimp only [x]
    rw [sub_eq_add_neg i (1 : ℤ), add_comm i, zpow_add, zpow_neg_one]
    rfl
  obtain ⟨s, hs, B, hB, h⟩ := D.local_estimates hT hβ hβ1
  obtain ⟨G, hG⟩ := D.inverse_bound T C.coordinates J
  refine ⟨x, fun i => D.chart (x i), ?_, ?_, (fun i =>
    ⟨C.centre (C.pick (x i)), x i, D.coord (x i), rfl⟩), by simp only [x, zpow_zero, Equiv.Perm.one_apply]⟩
  · simp only [x, zpow_zero, Equiv.Perm.one_apply, D.chart_zero]
  · refine ⟨{
      f := fun i => D.rep (x i)
      K := fun i => D.data.K (x i)
      B := B
      s := s
      G := G
      B_pos := hB
      s_pos := hs
      K_one := fun i => D.data.one_le_K _
      next := fun i => by rw [hn]; exact D.data.K_apply_le (x i)
      prev := fun i => by rw [hp]; exact D.data.K_symm_apply_le (x i)
      inv_bound := fun i => hG (x i)
      dom := fun i p hq => (h (x i) p hq).1
      radial := fun i p hq => (h (x i) p hq).2.1
      step := fun i p hq => by rw [hn]; exact (h (x i) p hq).2.2.1
      zero := fun i => D.rep_zero (x i)
      linear := fun i => D.rep_deriv (x i)
      c1 := fun i p hq => (h (x i) p hq).2.2.2.1
      holder := fun i p hq => (h (x i) p hq).2.2.2.2 }⟩

theorem exists_steps {β : ℝ} (hT : IsC1PlusHolder I I β T)
    (hβ : 0 < β) (hβ1 : β ≤ 1) (z : D.data.reg) :
    ∃ (x : ℤ → D.data.reg) (Φ : ℤ → OpenPartialHomeomorph W M),
      Φ 0 0 = (z : M) ∧ Nonempty (LocalSteps T.toHomeomorph.toEquiv
        (fun i => D.step (x i)) Φ β ε) ∧
      (∀ i, ∃ (c w : M) (J' : W ≃L[ℝ] E), Φ i = affineChart I c w J') := by
  obtain ⟨x, Φ, h, h', ha, _⟩ := D.exists_steps_center hT hβ hβ1 z
  exact ⟨x, Φ, h, h', ha⟩

end SmoothDynamics.Pesin.GapLinearData
