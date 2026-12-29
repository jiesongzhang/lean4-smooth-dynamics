import TheoremBBridge.VerticalOrient

/-!
# The signed center multiplier

In the continuous orientation selected by a transverse coordinate,
the multiplier is a continuous quotient. Its absolute value is the
intrinsic line expansion.
-/

open MeasureTheory Manifold Bundle Filter Module Set
open SmoothDynamics.Frame SmoothDynamics.GrowthTransport
open scoped Topology Manifold

namespace LedrappierYoung.Vertical

noncomputable section

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "TX(" d "," N ")" => (fun z : N => TangentSpace I(d) z)


open scoped ContDiff MeasureTheory
open RenormalisationCLT.Pesin InvariantGraphs InvariantGraphs.CenterArc
open LedrappierYoung.StrongArc

variable {M V : Type} [MetricSpace M] [ChartedSpace E(3) M] [IsManifold I(3) ∞ M]
    [RiemannianBundle TX(3,M)] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {α : ℝ} {f : C1PlusHolderDiffeo I(3) M α}
    {C : ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}
    {Q : SmoothFrame 3 M V} {z : V →L[ℝ] ℝ}

namespace Transverse

set_option maxHeartbeats 900000

variable [FiniteDimensional ℝ V] (hz : Transverse Q C z) (h : InvariantTangentLine 3 f C)

private theorem continuous_action (Q : SmoothFrame 3 M V) (f : C1PlusHolderDiffeo I(3) M α)
    {u : M → V} (hu : Continuous u) :
    Continuous (fun x => Q.action f x (u x)) := by
  let B := Module.finBasis ℝ V
  have hc (w : V) : Continuous (fun x => Q.action f x w) :=
    Q.inverse_smooth.continuous.comp ((f.holder.1.continuous_tangentMap le_rfl).comp
      (Q.section_smooth w).continuous)
  have he (x : M) : Q.action f x (u x) =
      ∑ i, B.coord i (u x) • Q.action f x (B i) := by
    have hv : ∑ i, B.coord i (u x) • B i = u x := B.sum_repr (u x)
    conv_lhs => rw [← hv]
    rw [map_sum]
    simp only [map_smul]
  simp_rw [he]
  exact continuous_finsetSum _ fun i _ =>
    ((B.coord i).continuous_of_finiteDimensional.comp hu).smul (hc _)

/-- Coordinate quotient for the signed Jacobian. -/
def coefficient (x : M) : ℝ := z (Q.action f x (hz.unit h x)) / z (hz.unit h (f x))

theorem coefficient_continuous : Continuous (hz.coefficient h) :=
  (z.continuous.comp (continuous_action Q f (hz.continuous h))).div
    (z.continuous.comp ((hz.continuous h).comp f.holder.1.continuous))
    (fun x => (hz.unit_spec h (f x)).2.2.ne')

theorem action (x : M) : Q.action f x (hz.unit h x) = hz.coefficient h x • hz.unit h (f x) := by
  have hu (y : M) : Q.q y (hz.unit h y) ≠ 0 :=
    norm_ne_zero_iff.mp (((Q.q y).norm_map _).trans_ne ((hz.unit_spec h y).1.trans_ne one_ne_zero))
  have hm := h.invariant x _ (hz.unit_spec h x).2.1
  rw [h.span (hz.unit_spec h (f x)).2.1 (hu _), ← Q.action_apply] at hm
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hm
  rw [← map_smul] at ha
  have he := (Q.q _).injective ha
  rw [coefficient, ← he, map_smul, smul_eq_mul,
    mul_div_cancel_right₀ _ (hz.unit_spec h (f x)).2.2.ne']

theorem abs_coefficient (x : M) : |hz.coefficient h x| = lineExpansion 3 f C x := by
  have ht := h.norm_eq x (hz.unit_spec h x).2.1
  rw [← Q.action_apply, hz.action h, LinearIsometryEquiv.norm_map, norm_smul,
    Real.norm_eq_abs, (hz.unit_spec h (f x)).1, mul_one, LinearIsometryEquiv.norm_map,
    (hz.unit_spec h x).1, mul_one] at ht
  exact ht

end Transverse

end
end LedrappierYoung.Vertical
