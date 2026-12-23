import PesinBridge.TubeTest
import PesinBridge.ReturnDistortion

/-!
# Uniform forward Hölder estimates on one positive block

Use countably many scales to test the mass of strict violations at each
forward time. If the graph of the observable has positive local mass
at every point in the tube, any strict violation in the half-radius
tube would be detected by such a test.
-/

open Filter MeasureTheory Set Topology
open scoped MeasureTheory

namespace InvariantGraphs

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} {f : X ≃ X} {t β : ℝ} {ψ : X → ℝ} {du : ℕ}

/-- A strict failure of the estimate is open in the graph variables. -/
private theorem holder_of_null_violations {g : X → X} {x w : X} {r L : ℝ}
    (hg : Continuous g) (hβ : 0 < β) (hr : 0 < r) (hw : w ∈ Tube f t (r / 2) x)
    (hpos : ∀ U ∈ 𝓝 (w, ψ (g w)), ∀ R > (0 : ℝ),
      0 < (μH[(du : ℝ)] : Measure X) (Tube f t R w ∩ {y | (y, ψ (g y)) ∈ U}))
    (hnull : (μH[(du : ℝ)] : Measure X) (Tube f t r x ∩
      {y | L * dist (g x) (g y) ^ β < |ψ (g x) - ψ (g y)|}) = 0) :
    |ψ (g x) - ψ (g w)| ≤ L * dist (g x) (g w) ^ β := by
  by_contra! hbad
  let U := {p : X × ℝ | L * dist (g x) (g p.1) ^ β < |ψ (g x) - p.2|}
  have ho : IsOpen U := isOpen_lt
    (continuous_const.mul ((continuous_const.dist (hg.comp continuous_fst)).rpow_const
      fun _ => Or.inr hβ.le)) (continuous_const.sub continuous_snd).abs
  have hp := hpos U (ho.mem_nhds hbad) _ (half_pos hr)
  apply hp.ne'
  apply measure_mono_null _ hnull
  rintro y ⟨hy, hy'⟩
  exact ⟨tube_mono (add_halves r).le (tube_add hw hy), hy'⟩

variable [CompactSpace X] [IsProbabilityMeasure μ]

/-- Pointwise constants suffice. Only the exponent must be chosen before
the center, and no measurable choice of radii or constants is needed. -/
theorem forwardHolderBlock_of_pointwise (hi : Continuous f.symm) (hc : Continuous f)
    (hd : 0 < du) (hm : Measurable ψ) (hβ : 0 < β)
    (hf : ∀ᵐ x ∂μ, (μH[(du : ℝ)] : Measure X) (Tube f t 1 x) ≠ ⊤)
    (hpos : ∀ᵐ x ∂μ, ∀ j : ℕ, ∀ w ∈ Tube f t 1 x, ∀ U ∈ 𝓝 (w, ψ (f^[j] w)),
      ∀ R > (0 : ℝ), 0 < (μH[(du : ℝ)] : Measure X)
        (Tube f t R w ∩ {y | (y, ψ (f^[j] y)) ∈ U}))
    (h : ∀ᵐ x ∂μ, ∃ r C D : ℝ, 0 < r ∧ 0 ≤ C ∧ 0 < D ∧
      ∀ w ∈ Tube f t r x, ∀ j : ℕ, |ψ (f^[j] x) - ψ (f^[j] w)| ≤
        C * Real.exp (D * j) * dist (f^[j] x) (f^[j] w) ^ β) :
    ForwardHolderBlock μ f t ψ := by
  obtain ⟨N, hsub, hN, hz⟩ := exists_measurable_superset_of_null (ae_iff.mp (hf.and hpos))
  have good (x : X) (hx : x ∈ Nᶜ) := not_not.mp (mt (@hsub x) hx)
  let K (n : ℕ) := (n : ℝ) + 1
  let r (n : ℕ) := 1 / K n
  have hk (n : ℕ) : 0 < K n := by unfold K; positivity
  have hr (n : ℕ) : 0 < r n := one_div_pos.mpr (hk n)
  have hr' (n : ℕ) : r n ≤ 1 := by
    rw [show r n = 1 / K n from rfl, div_le_iff₀ (hk n), one_mul]
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  let Z (n j : ℕ) := {p : X × X |
    K n * Real.exp (K n * j) * dist (f^[j] p.1) (f^[j] p.2) ^ β <
      |ψ (f^[j] p.1) - ψ (f^[j] p.2)|}
  have hZ (n j : ℕ) : MeasurableSet (Z n j) := by
    have h₁ : Measurable fun p : X × X => f^[j] p.1 := (hc.iterate j).measurable.comp measurable_fst
    have h₂ : Measurable fun p : X × X => f^[j] p.2 := (hc.iterate j).measurable.comp measurable_snd
    exact measurableSet_lt (measurable_const.mul ((h₁.dist h₂).pow_const β))
      (continuous_abs.measurable.comp ((hm.comp h₁).sub (hm.comp h₂)))
  let A (n : ℕ) := ⋂ j : ℕ, {x | x ∈ Nᶜ ∧ (μH[(du : ℝ)] : Measure X)
    (Tube f t (r n) x ∩ {y | (x, y) ∈ Z n j}) = 0}
  have hA (n : ℕ) : MeasurableSet (A n) :=
    MeasurableSet.iInter fun j => measurable_tube_test_le hi hd hN.compl
      (fun x hx => (good x hx).1) (hr' n) (hZ n j)
  have hfull : ∀ᵐ x ∂μ, x ∈ ⋃ n, A n := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz, h] with x hx hest
    obtain ⟨R, C, D, hR, hC, _, he⟩ := hest
    obtain ⟨n, hn⟩ := exists_nat_ge (max (1 / R) (max C D))
    have hn' : max (1 / R) (max C D) ≤ K n := hn.trans (le_add_of_nonneg_right one_pos.le)
    obtain ⟨hrn, hcn, hdn⟩ := (max_le_iff.mp hn').imp_right max_le_iff.mp
    have hrad : r n ≤ R := (one_div_le (hk n) hR).mpr hrn
    refine mem_iUnion.mpr ⟨n, mem_iInter.mpr fun j => ⟨hx, ?_⟩⟩
    refine measure_mono_null ?_ measure_empty
    rintro y ⟨hy, hy'⟩
    refine (not_lt_of_ge ((he y (tube_mono hrad hy) j).trans ?_) hy').elim
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg hcn
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hdn (Nat.cast_nonneg j)))
      hC (Real.exp_pos _).le) (Real.rpow_nonneg dist_nonneg _)
  have hne : μ (⋃ n, A n) ≠ 0 := by
    intro hzero
    obtain ⟨x, hx, hx'⟩ := (hfull.and (measure_eq_zero_iff_ae_notMem.mp hzero)).exists
    exact hx' hx
  obtain ⟨n, hn⟩ := exists_measure_pos_of_not_measure_iUnion_null hne
  refine ⟨A n, r n / 2, β, K n, K n, hA n, hn, half_pos (hr n), hβ,
    (hk n).le, hk n, ?_⟩
  intro x hx w hw j
  obtain ⟨hx', hnull⟩ := mem_iInter.mp hx j
  have hw' := tube_mono ((half_le_self (hr n).le).trans (hr' n)) hw
  exact holder_of_null_violations (hc.iterate j) hβ (hr n) hw
    ((good x hx').2 j w hw') hnull

end InvariantGraphs
