module

public import PesinBridge.DArcAE
public import SmoothDynamics.PartialGrowth

/-!
# Invariant lines and the arc obstruction

The hypotheses concern a single application of the lifted derivative
and a single initial arc. An orientation change under the map is allowed.
Iterating the chain rule gives the bounds for every iterated arc.
In particular, a positive center exponent cannot hold on an arclength
positive part of any such arc, even if it holds almost everywhere in the
ambient invariant measure.
-/

@[expose] public section

open MeasureTheory Set Filter SmoothDynamics.GrowthTransport
open scoped Topology

namespace InvariantGraphs.CenterArc

variable {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : V → V} {γ : ℝ → V} {z : V →L[ℝ] ℝ} {D K l r : ℝ}
    {proj : V → X} {f : X → X} {e : X → V} {d : X → ℝ}

/-- A lifted map covering the base dynamics, with signed one-step
expansion in the given unit direction. -/
structure InvariantLine (F : V → V) (proj : V → X) (f : X → X) (e : X → V)
    (d : X → ℝ) : Prop where
  smooth : ContDiff ℝ 1 F
  cover : Function.Semiconj proj F f
  unit : ∀ x, ‖e x‖ = 1
  nonzero : ∀ x, d x ≠ 0
  step : ∀ p, fderiv ℝ F p (e (proj p)) = d (proj p) • e (f (proj p))

/-- A regular arc in the given line, with arbitrary speed. -/
def Tangent (proj : V → X) (e : X → V) (γ : ℝ → V) (l r : ℝ) : Prop :=
  ∀ t ∈ Icc l r, ∃ a : ℝ, a ≠ 0 ∧ deriv γ t = a • e (proj (γ t))

/-- The absolute center expansion over the first n steps. -/
noncomputable def jac (f : X → X) (d : X → ℝ) (x : X) (n : ℕ) : ℝ :=
  ∏ i ∈ Finset.range n, |d (f^[i] x)|

theorem uniform_cone [TopologicalSpace X] [CompactSpace X] (he : Continuous e)
    (hz : ∀ x, z (e x) ≠ 0) : ∃ K > (0:ℝ), ∀ x, 1 ≤ K * |z (e x)| := by
  have h : Continuous fun x => |z (e x)|⁻¹ :=
    (z.continuous.comp he).abs.inv₀ (fun x => abs_ne_zero.mpr (hz x))
  obtain ⟨K,hK⟩ := (isCompact_range h).bddAbove
  refine ⟨max 1 K, one_pos.trans_le (le_max_left _ _), fun x => ?_⟩
  exact (inv_le_iff_one_le_mul₀ (abs_pos.mpr (hz x))).mp
    ((hK (mem_range_self x)).trans (le_max_right _ _))

theorem velocity_step (hf : ContDiff ℝ 1 F) (hg : ContDiff ℝ 1 γ) (n : ℕ) (t : ℝ) :
    velocity F γ (n+1) t = fderiv ℝ F (F^[n] (γ t)) (velocity F γ n t) := by
  unfold velocity
  rw [Function.iterate_succ',Function.comp_assoc]
  exact (((hf.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_curve hf hg n t)).deriv

namespace InvariantLine

theorem velocity_formula (h : InvariantLine F proj f e d) (hg : ContDiff ℝ 1 γ)
    {t a : ℝ} (ht : deriv γ t = a • e (proj (γ t))) (n : ℕ) :
    velocity F γ n t = (a * ∏ i ∈ Finset.range n, d (f^[i] (proj (γ t)))) •
      e (f^[n] (proj (γ t))) := by
  induction n with
  | zero => simpa [velocity] using ht
  | succ n ih =>
    rw [velocity_step h.smooth hg, ih, map_smul, Finset.prod_range_succ,
      Function.iterate_succ_apply', ← h.cover.iterate_right n (γ t), h.step,
      smul_smul,mul_assoc]

theorem norm_velocity (h : InvariantLine F proj f e d) (hg : ContDiff ℝ 1 γ)
    {t a : ℝ} (ht : deriv γ t = a • e (proj (γ t))) (n : ℕ) :
    ‖velocity F γ n t‖ = |a| * jac f d (proj (γ t)) n := by
  rw [h.velocity_formula hg ht, norm_smul, h.unit, mul_one, Real.norm_eq_abs, abs_mul,
    Finset.abs_prod, jac]

theorem cone_iterates (h : InvariantLine F proj f e d) (hg : ContDiff ℝ 1 γ)
    (htan : Tangent proj e γ l r) (hcone : ∀ x, 1 ≤ K * |z (e x)|) :
    (∀ n t, t ∈ Icc l r → z (velocity F γ n t) ≠ 0) ∧
    (∀ n t, t ∈ Icc l r → ‖velocity F γ n t‖ ≤ K * |z (velocity F γ n t)|) := by
  have hz (x : X) : z (e x) ≠ 0 := fun hz' => by
    have hu := hcone x
    rw [hz', abs_zero, mul_zero] at hu
    exact zero_lt_one.not_ge hu
  constructor
  · intro n t ht
    obtain ⟨a,ha,he⟩ := htan t ht
    rw [h.velocity_formula hg he, map_smul, smul_eq_mul]
    exact mul_ne_zero (mul_ne_zero ha (Finset.prod_ne_zero_iff.mpr fun _ _ => h.nonzero _)) (hz _)
  · intro n t ht
    obtain ⟨a,_,he⟩ := htan t ht
    rw [h.velocity_formula hg he, norm_smul, Real.norm_eq_abs, h.unit, mul_one,
      map_smul, smul_eq_mul, abs_mul _ (z _), mul_left_comm K]
    exact le_mul_of_one_le_right (abs_nonneg _) (hcone _)

/-- A direct estimate in terms of the one-step hypotheses. -/
theorem length_bound (h : InvariantLine F proj f e d) (hg : ContDiff ℝ 1 γ)
    (hlr : l ≤ r) (htan : Tangent proj e γ l r)
    (hD : ∀ p, |z (F p) - z p| ≤ D) (hK : 0 ≤ K)
    (hcone : ∀ x, 1 ≤ K * |z (e x)|) (n : ℕ) :
    (∫ t in Icc l r, ‖velocity F γ n t‖) ≤ K * (|z (γ r) - z (γ l)| + 2 * D * n) := by
  obtain ⟨h₀,h₁⟩ := h.cone_iterates hg htan hcone
  exact CenterArc.length_bound h.smooth hg hlr hD hK h₀ h₁ n

/-- The exceptional set for arclength can be taken to be the set
where the center Jacobian has a positive Lyapunov exponent. -/
theorem ae_no_positive_center_rate (h : InvariantLine F proj f e d) (hg : ContDiff ℝ 1 γ)
    (hlr : l ≤ r) (htan : Tangent proj e γ l r)
    (hD : ∀ p, |z (F p) - z p| ≤ D) (hK : 0 ≤ K)
    (hcone : ∀ x, 1 ≤ K * |z (e x)|) :
    ∀ᵐ t ∂arcLengthMeasure γ l r, ¬ ∃ c > (0:ℝ), HasRate (jac f d (proj (γ t))) c := by
  obtain ⟨h₀,h₁⟩ := h.cone_iterates hg htan hcone
  filter_upwards [ae_no_positive_rate h.smooth hg hlr hD hK h₀ h₁,
    arcLengthMeasure_ac.ae_le (ae_restrict_mem measurableSet_Icc)] with t ht ht'
  rintro ⟨c,hc,hr⟩
  obtain ⟨a,ha,he⟩ := htan t ht'
  have hprod := (hasRate_const (abs_pos.mpr ha)).mul hr
  rw [zero_add] at hprod
  refine ht ⟨c,hc,hprod.2.congr' ?_⟩
  exact Eventually.of_forall fun n => by simp only [h.norm_velocity hg he]

end InvariantLine

end InvariantGraphs.CenterArc
