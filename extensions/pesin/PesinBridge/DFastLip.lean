import PesinBridge.WindowTrackingStep
import PesinBridge.DFastClosed

/-!
# Fast partners satisfy a linear estimate in the tube radius

The estimate uses the graph recurrence only. In particular it does
not use differentiability of a fast leaf of the lifted map.
-/

open MeasureTheory Filter Finset Real
open scoped Topology

namespace InvariantGraphs

private theorem initial_decay_bound {t u c C D : ℝ} {L v : ℕ → ℝ}
    (hut : u < t) (huc : u < c) (hC : 0 < C) (hD : 0 ≤ D)
    (hl : ∀ n, 0 < L n)
    (hp : ∀ n : ℕ, ∏ i ∈ range n, L i ≤ C * exp (u*n))
    (hrec : ∀ n : ℕ, v n ≤ L n * v (n+1) + D * exp (-t * n))
    (hj : ∀ n : ℕ, ∃ j ≥ n, v j ≤ 2 * exp (-c * j)) :
    v 0 ≤ C * D * (1 - exp (u - t))⁻¹ := by
  let B := C * D * (1 - exp (u - t))⁻¹
  let P := fun n => ∏ i ∈ range n, L i
  have hr : exp (u-t) < 1 := exp_lt_one_iff.mpr (sub_neg.mpr hut)
  have hB : C * D + B * exp (u-t) = B := by
    unfold B
    field_simp [(sub_pos.mpr hr).ne']
    ring
  have h (n : ℕ) : v 0 + B * exp (u-t) ^ n ≤ P n * v n + B := by
    induction n with
    | zero => simp [P]
    | succ n ih =>
      have hstep : P n * v n ≤ P (n+1) * v (n+1) + C * D * exp (u-t) ^ n := by
        have hnn : 0 ≤ P n := prod_nonneg fun i _ => (hl i).le
        refine (mul_le_mul_of_nonneg_left (hrec n) hnn).trans ?_
        rw [mul_add,← mul_assoc]
        have hsucc : P (n+1) = P n * L n := prod_range_succ L n
        rw [hsucc]
        apply add_le_add_right
        refine (mul_le_mul_of_nonneg_right (hp n) (by positivity :
          0 ≤ D * exp (-t*n))).trans_eq ?_
        rw [mul_mul_mul_comm,← exp_add,← exp_nat_mul]
        congr 2
        ring
      rw [pow_succ]
      linarith only [ih,hstep,congrArg (fun z : ℝ => z * exp (u-t) ^ n) hB]
  choose j hj hsmall using hj
  have ht : Tendsto j atTop atTop := tendsto_atTop_mono hj tendsto_id
  have ht' := tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_natCast_atTop_atTop.comp ht).const_mul_atTop (sub_pos.mpr huc))
  have hlim : Tendsto (fun n => 2 * C * exp (-((c-u) * j n)) + B) atTop (𝓝 B) := by
    simpa only [Function.comp_def,mul_zero,zero_add] using ((ht'.const_mul (2*C)).add_const B)
  refine ge_of_tendsto hlim (Eventually.of_forall fun n => ?_)
  have hb : 0 ≤ B := mul_nonneg (mul_nonneg hC.le hD) (inv_nonneg.mpr (sub_pos.mpr hr).le)
  refine (le_add_of_nonneg_right (by positivity : 0 ≤ B * exp (u-t) ^ j n)).trans
    ((h (j n)).trans (add_le_add_left ?_ _))
  have hnn : 0 ≤ P (j n) := prod_nonneg fun i _ => (hl i).le
  refine (mul_le_mul_of_nonneg_left (hsmall n) hnn).trans ?_
  refine (mul_le_mul_of_nonneg_right (hp (j n)) (by positivity :
    0 ≤ 2 * exp (-c * j n))).trans_eq ?_
  rw [mul_mul_mul_comm,← exp_add,mul_comm C]
  congr 2
  ring

variable {X Z : Type} [MetricSpace X] [MeasurableSpace X] [CompactSpace X]
    [MetricSpace Z] {μ : Measure X} {f : X ≃ X} {F : Z ≃ Z} {φ : X → Z} {u e t τ : ℝ}

theorem VerticalWindowBound.fast_lipschitz (hv : VerticalWindowBound μ f φ u e)
    (hm : Continuous φ) (hφ : Function.Semiconj φ f F)
    (ht : 0 < t) (hut : u < t) (huτ : u < τ) :
    ∀ᵐ x ∂μ, ∃ δ > (0:ℝ), ∃ B > (0:ℝ), ∀ r : ℝ, 0 ≤ r → r < δ →
      ∀ y ∈ Tube f t r x, φ y ∈ FastLeaf F τ (φ x) → dist (φ x) (φ y) ≤ B*r := by
  obtain ⟨c,huc,hc⟩ := exists_between huτ
  obtain ⟨G,U,_,hU,h⟩ := hv
  filter_upwards [hU] with x hx
  obtain ⟨C,D,δ,hC,hD,hδ,hstep⟩ := h (G x)
  obtain ⟨ρ,hρ,hsmall⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hm) δ hδ
  have hc' := zero_lt_one.trans_le hC
  have he' := sub_pos.mpr (exp_lt_one_iff.mpr (sub_neg.mpr hut))
  refine ⟨ρ,hρ,C*D*(1-exp (u-t))⁻¹,by positivity,?_⟩
  intro r hr hr' y hy hy'
  have hbase (n : ℕ) : dist (f.symm^[n] x) (f.symm^[n] y) < ρ :=
    (hy n).trans_lt ((mul_le_of_le_one_right hr
      (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le)
        (Nat.cast_nonneg n)))).trans_lt hr')
  obtain ⟨L,hL,hprod,hv⟩ := hstep x hx le_rfl y
  let v (i : ℕ) := dist (φ (f.symm^[i] x)) (φ (f.symm^[i] y))
  have hrec (i : ℕ) : v i ≤ L i * v (i+1) + D*r * exp (-t*i) := by
    refine (hv i (hsmall (hbase _)).le).trans (add_le_add_right ?_ _)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((hy (i+1)).trans ?_) hD.le
    apply mul_le_mul_of_nonneg_left _ hr
    apply exp_le_exp.mpr
    rw [Nat.cast_succ]
    linarith
  have hbound (n : ℕ) : ∏ i ∈ range n, L i ≤ C * exp (u*n) := by
    simpa only [Nat.cast_zero,sub_zero,mul_zero,add_zero,Nat.Ico_zero_eq_range] using
      hprod 0 n (Nat.zero_le n)
  have hrhs := initial_decay_bound hut huc hc' (mul_nonneg hD.le hr) hL hbound hrec
    (fast_window_exists hφ hc hy')
  refine hrhs.trans_eq ?_
  ring

end InvariantGraphs
