import TheoremBBridge.AmbientOverlap

/-!
# Ambient lower bound from two local overlap tests

The weight compares the product of the two word distributions to their
joint law. The two labels providing local geometry play no role in that
ratio. In particular, neither has to be a complete one-sided history.
-/

open MeasureTheory Filter Metric Set ErgodicTheory.Multifractal
open SmoothDynamics.GrowthTransport SmoothDynamics.LocalDimension
open SmoothDynamics.ConditionalPlaques SmoothDynamics.ConditionalTower
open SmoothDynamics.Subordinate SmoothDynamicsErgodic LedrappierYoung
open scoped Topology ENNReal NNReal

namespace InvariantGraphs.TwoSided.Counting

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ X} {p q : Block X}
    {S : Set X} {A B : Label X} {P Q : ℕ → Block X} {s t : ℕ → ℝ} {χ d e : ℝ}

private theorem paired_ratio (ht : Ergodic T μ) (hi : Ergodic T.symm μ)
    (p q : Block X) :
    let P := centeredWord ht.measurable p.meas
    let Q := centeredWord hi.measurable q.meas
    ∀ᵐ x ∂μ, HasRate (fun n => ratio μ (μ.prod μ)
      (fun x => ((P n).read x, (Q n).read x))
      (fun y : X × X => ((P n).read y.1, (Q n).read y.2)) x) 0 := by
  intro P Q
  have hp := crossWord_rates ht hi.measurable p.meas q.meas
  have hq := crossWord_rates hi ht.measurable q.meas p.meas
  have hP (n : ℕ) : (P n).Coarser (P n) := fun _ _ h => h
  have hQ (n : ℕ) : (Q n).Coarser (Q n) := fun _ _ h => h
  have hj := pair_rate (measurable_past hi.measurable q.meas)
    (measurable_past (T := T.symm) ht.measurable p.meas) hP hQ (centeredWord_le_future ht.measurable p.meas)
    (hp.mono fun _ h => h.2) (hp.mono fun _ h => h.1)
    (hq.mono fun _ h => h.2) (hq.mono fun _ h => h.1)
    (hp.mono fun _ h => h.1) (hq.mono fun _ h => h.1)
  filter_upwards [hp, hq, hj] with x hu' hv' h
  have hratio := (hu'.2.mul hv'.2).div h
  rw [sub_self] at hratio
  have hm (n : ℕ) : (μ.prod μ).real ((fun z : X × X => ((P n).read z.1, (Q n).read z.2))
      ⁻¹' {((P n).read x, (Q n).read x)}) =
      μ.real ((P n).cell x) * μ.real ((Q n).cell x) := by
    have heq : (fun z : X × X => ((P n).read z.1, (Q n).read z.2))
        ⁻¹' {((P n).read x, (Q n).read x)} = (P n).cell x ×ˢ (Q n).cell x := by
      ext z
      exact Prod.mk.injEq .. |>.to_iff
    rw [heq, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]
    rfl
  unfold ratio
  simp_rw [hm]
  exact hratio

/-- For the ambient lower bound, joint matches can have arbitrary
diameter. Only the covering part of the incidence comparison is used. -/
theorem le_dimH_of_overlap (ht : Ergodic T μ) (hi : Ergodic T.symm μ)
    (p q : Block X) (hS : MeasurableSet S) (hs : 0 < μ S)
    (hχ : 0 < χ) (hs' : HasRate s (-χ)) (ht' : HasRate t (-χ))
    (H : LeafOverlap μ S A (centeredWord ht.measurable p.meas) (scale (-χ)) s)
    (G : LeafOverlap μ S B (centeredWord hi.measurable q.meas) (scale (-χ)) t)
    (hd : ∀ᵐ x ∂μ, HasLocalDimension (A.law μ x) x d)
    (he : ∀ᵐ x ∂μ, HasLocalDimension (B.law μ x) x e) :
    ENNReal.ofReal (d + e) ≤ dimH S := by
  let P := centeredWord ht.measurable p.meas
  let Q := centeredWord hi.measurable q.meas
  have hgeom : Transverse S P Q (scale (-χ)) (fun _ => diam (univ : Set X) + 1) :=
    .of_forall fun _ _ _ _ _ _ _ =>
      (dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)).trans_lt
        (lt_add_one _)
  have hj := (hgeom.joint hS).lower (σ := μ) (τ := μ.prod μ)
  apply le_dimH_of_upper_rate hs hχ
  filter_upwards [hj, H.upper hS, G.upper hS, paired_ratio ht hi p q, hd, he]
    with x hx hu hv hw hdx hex hxS
  have h₁ := loss_rate.mul (HasExponent.hasRate hdx hχ hs')
  have h₂ := loss_rate.mul (HasExponent.hasRate hex hχ ht')
  have h := (loss_rate.mul (h₁.mul h₂)).div hw
  simp only [zero_add, sub_zero, ← add_mul] at h
  refine ⟨_, h, ?_⟩
  filter_upwards [hx hxS, hu hxS, hv hxS, hw.1] with n hn h₁n h₂n hn'
  refine (le_div_iff₀' hn').mpr (hn.trans (mul_le_mul_of_nonneg_left ?_ (loss_pos n).le))
  rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]
  exact mul_le_mul h₁n h₂n measureReal_nonneg (mul_nonneg (loss_pos n).le measureReal_nonneg)

end InvariantGraphs.TwoSided.Counting
