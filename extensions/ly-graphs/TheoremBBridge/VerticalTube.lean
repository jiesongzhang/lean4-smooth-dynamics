import TheoremBBridge.SlopePast
import PesinBridge.FastEntropyFormula

/-!
# Backward center blocks supporting whole unstable patches

Continuity of the one-step expansion transfers a backward product
estimate to an entire small tube with a reduced rate. Local support
of the conditional law then puts a smaller tube in the support of the
ambient measure restricted to the common expansion block.
-/

open Filter MeasureTheory ProbabilityTheory Set InvariantGraphs
open SmoothDynamics.ConditionalPlaques SmoothDynamics.ConditionalTower
open scoped Topology

namespace LedrappierYoung.Vertical

open LedrappierYoung.StrongArc

variable {X : Type} [MetricSpace X] {f : X ≃ X} {v : X → ℝ} {c R t : ℝ} {x y : X}

omit [MetricSpace X] in
private theorem compare_past (hv : ∀ z, 0 < v z) (h : ∀ n : ℕ,
    v (f.symm^[n] x) ≤ Real.exp (c/4) * v (f.symm^[n] y)) (n : ℕ) :
    pastProduct f v n x ≤ Real.exp (c/4) ^ n * pastProduct f v n y := by
  induction n generalizing x y with
  | zero => simp [pastProduct]
  | succ n ih =>
    have hi := ih (x := f.symm x) (y := f.symm y) (fun m => h (m+1))
    rw [pastProduct, pastProduct, pow_succ]
    exact (mul_le_mul hi (h 1) (hv _).le
      (mul_nonneg (by positivity) (pastProduct_pos f hv _ _).le)).trans_eq (by rw [Function.iterate_one]; ring)

variable [CompactSpace X]

theorem tube_in_block (hv : ∀ z, 0 < v z) (hvc : Continuous v)
    (hc : 0 < c) (ht : 0 ≤ t) :
    ∃ R > (0 : ℝ), ∀ k (x : X), x ∈ centerBlock f v c k →
      Tube f t R x ⊆ centerBlock f v (c/2) k := by
  have hu := CompactSpace.uniformContinuous_of_continuous
    (hvc.log (fun z => (hv z).ne'))
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuous_iff.mp hu (c / 4) (by positivity)
  refine ⟨δ/2, by positivity, fun k x hx y hy n => ?_⟩
  have h (i : ℕ) : v (f.symm^[i] x) ≤ Real.exp (c/4) * v (f.symm^[i] y) := by
    have he : Real.exp (-t * i) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (by positivity))
    have hh := hd ((hy i).trans_lt ((mul_le_of_le_one_right (by positivity) he).trans_lt
      (half_lt_self hδ)))
    rw [Real.dist_eq] at hh
    rw [← Real.log_le_log_iff (hv _) (mul_pos (Real.exp_pos _) (hv _)),
      Real.log_mul (Real.exp_pos _).ne' (hv _).ne', Real.log_exp]
    exact (sub_le_iff_le_add.mp (le_of_lt ((abs_lt.mp hh).2)))
  apply (hx n).trans
  apply (mul_le_mul_of_nonneg_left (compare_past hv h n)
    (show 0 ≤ (k : ℝ) * Real.exp (-(c/2)) ^ n by positivity)).trans_eq
  rw [← mul_assoc, mul_assoc (k : ℝ), ← mul_pow, ← Real.exp_add,
    show -(c / 2) + c / 4 = -(c / 2 / 2) by ring]

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- The pointwise choice of a product constant is made from a countable
family. Hence the support assertion is simultaneous for all choices. -/
theorem ae_supported_block (T : X ≃ₜ X) (hv : ∀ z, 0 < v z) (hvc : Continuous v)
    (hc : 0 < c) (ht : 0 ≤ t)
    (hb : ∀ᵐ x ∂μ, ∃ k : ℕ, x ∈ centerBlock T.toEquiv v c k)
    {a : X → ℕ → Bool} (ha : Measurable a)
    (hs : ∀ᵐ x ∂μ, TubeSupport T.toEquiv t x (law μ a x)) :
    ∀ᵐ x ∂μ, ∃ k : ℕ, 1 ≤ k ∧ ∃ r > (0 : ℝ),
      Tube T.toEquiv t r x ⊆ (μ.restrict (centerBlock T.toEquiv v (c/2) k)).support := by
  let G := centerBlock T.toEquiv v (c/2)
  have hall : ∀ᵐ z ∂μ, ∀ k : ℕ, z ∈ G k → z ∈ (μ.restrict (G k)).support :=
    ae_all_iff.mpr fun k => (ae_restrict_iff'
      (isClosed_centerBlock T hvc (c/2) k).measurableSet).mp Measure.support_mem_ae
  obtain ⟨R, hR, hbound⟩ := tube_in_block (f := T.toEquiv) hv hvc hc ht
  filter_upwards [hb, hs, ae_ae_condExpKernel ha.comap_le hall] with x hx hx' hfull
  obtain ⟨k,hk⟩ := hx
  obtain ⟨r,hr,hpos⟩ := hx' R hR
  have hG : Tube T.toEquiv t R x ⊆ G (k+1) :=
    hbound (k+1) x ((centerBlock_mono T.toEquiv hv c (Nat.le_succ k)) hk)
  refine ⟨k+1, Nat.succ_pos k, r, hr, fun y hy => ?_⟩
  by_contra hn
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp
    (Measure.isClosed_support.isOpen_compl.mem_nhds hn)
  apply (hpos y hy ε hε).ne'
  apply measure_mono_null _ (ae_iff.mp hfull)
  intro z hz hp
  exact hball hz.1 (hp (k+1) (hG hz.2))

end LedrappierYoung.Vertical
