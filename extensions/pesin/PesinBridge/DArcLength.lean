module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Linarith

/-!
# A linear bound for lengths of lifted center arcs

Let the vertical displacement of a lift be bounded at one step. An
iterated center arc transverse to the horizontal plane has constant
vertical orientation along the arc, possibly depending on the iterate.
By the fundamental theorem of calculus its length is bounded by a fixed
multiple of the vertical endpoint difference. No extension of the arc to
a full circle, nor a bound on its period, is needed.
-/

@[expose] public section

open Set MeasureTheory

namespace InvariantGraphs.CenterArc

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : V → V} {γ : ℝ → V} {z : V →L[ℝ] ℝ} {D K l r : ℝ}

/-- Repeated bounded displacement gives at most linear deviation from
the initial vertical coordinate. -/
theorem displacement (hD : ∀ x, |z (F x) - z x| ≤ D) (x : V) (n : ℕ) :
    |z (F^[n] x) - z x| ≤ D * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Nat.cast_succ]
    exact (abs_sub_le _ (z (F^[n] x)) _).trans
      ((add_le_add (hD _) ih).trans_eq (by ring))

theorem span (hD : ∀ x, |z (F x) - z x| ≤ D) (x y : V) (n : ℕ) :
    |z (F^[n] x) - z (F^[n] y)| ≤ |z x - z y| + 2 * D * n := by
  have hx := displacement hD x n
  have hy := displacement hD y n
  rw [abs_sub_comm] at hy
  refine (abs_sub_le _ (z x) _).trans
    ((add_le_add hx ((abs_sub_le _ (z y) _).trans (add_le_add le_rfl hy))).trans_eq ?_)
  ring

/-- Continuity and transversality rule out an orientation change
in the interior, including when the derivative starts negative. -/
theorem orientation {v : ℝ → ℝ} (hlr : l ≤ r) (hv : ContinuousOn v (Icc l r))
    (h0 : ∀ t ∈ Icc l r, v t ≠ 0) :
    ∃ ε : ℝ, |ε| = 1 ∧ ∀ t ∈ Icc l r, |v t| = ε * v t := by
  have hleft := left_mem_Icc.mpr hlr
  rcases (h0 l hleft).lt_or_gt with h | h
  · refine ⟨-1,by simp,?_⟩
    intro t ht
    have hn : v t < 0 := by
      by_contra! h'
      obtain ⟨w,hw,he⟩ := isPreconnected_Icc.intermediate_value hleft ht hv
        (show (0:ℝ) ∈ Icc (v l) (v t) from ⟨h.le,h'⟩)
      exact h0 w hw he
    rw [abs_of_neg hn,neg_one_mul]
  · refine ⟨1,by simp,?_⟩
    intro t ht
    have hp : 0 < v t := by
      by_contra! h'
      obtain ⟨w,hw,he⟩ := isPreconnected_Icc.intermediate_value ht hleft hv
        (show (0:ℝ) ∈ Icc (v t) (v l) from ⟨h',h.le⟩)
      exact h0 w hw he
    rw [abs_of_pos hp,one_mul]

theorem length_le_span {v : ℝ → V} (hlr : l ≤ r)
    (hd : ∀ t ∈ Icc l r, HasDerivAt γ (v t) t) (hv : ContinuousOn v (Icc l r))
    (h0 : ∀ t ∈ Icc l r, z (v t) ≠ 0) (hK : 0 ≤ K)
    (hcone : ∀ t ∈ Icc l r, ‖v t‖ ≤ K * |z (v t)|) :
    (∫ t in Icc l r, ‖v t‖) ≤ K * |z (γ r) - z (γ l)| := by
  have hzc := z.continuous.comp_continuousOn hv
  obtain ⟨ε,hε,hor⟩ := orientation hlr hzc h0
  let w := fun t => ε * z (v t)
  let p := fun t => ε * z (γ t)
  have hc : ContinuousOn w (Icc l r) := continuousOn_const.mul hzc
  have hd' : ∀ t ∈ uIcc l r, HasDerivAt p (w t) t := by
    rw [uIcc_of_le hlr]
    exact fun t ht => (z.hasFDerivAt.comp_hasDerivAt t (hd t ht)).const_mul _
  have he : (∫ t in Icc l r, w t) = ε * (z (γ r) - z (γ l)) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hlr,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd' (hc.intervalIntegrable_of_Icc hlr)]
    exact (mul_sub _ _ _).symm
  calc
    _ ≤ ∫ t in Icc l r, K * w t :=
      setIntegral_mono_on hv.norm.integrableOn_Icc
        (continuousOn_const.mul hc).integrableOn_Icc measurableSet_Icc
        (fun t ht => (hcone t ht).trans_eq (congrArg (K * ·) (hor t ht)))
    _ = K * (ε * (z (γ r) - z (γ l))) := by rw [integral_const_mul, he]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans_eq (by rw [abs_mul,hε,one_mul])) hK

/-- The velocity in the lifted space, with the parameter of the starting arc. -/
noncomputable def velocity (F : V → V) (γ : ℝ → V) (n : ℕ) : ℝ → V :=
  deriv (F^[n] ∘ γ)

theorem smooth_curve (hf : ContDiff ℝ 1 F) (hg : ContDiff ℝ 1 γ) (n : ℕ) :
    ContDiff ℝ 1 (F^[n] ∘ γ) := by
  induction n with
  | zero => exact hg
  | succ n ih =>
    rw [Function.iterate_succ',Function.comp_assoc]
    exact hf.comp ih

theorem hasDerivAt_curve (hf : ContDiff ℝ 1 F) (hg : ContDiff ℝ 1 γ) (n : ℕ) (t : ℝ) :
    HasDerivAt (F^[n] ∘ γ) (velocity F γ n t) t :=
  ((smooth_curve hf hg n).differentiable one_ne_zero t).hasDerivAt

theorem continuous_velocity (hf : ContDiff ℝ 1 F) (hg : ContDiff ℝ 1 γ) (n : ℕ) :
    Continuous (velocity F γ n) := (smooth_curve hf hg n).continuous_deriv_one

/-- Length of each lifted iterate in terms of its initial vertical
endpoint difference and the one-step displacement. -/
theorem length_bound (hf : ContDiff ℝ 1 F) (hg : ContDiff ℝ 1 γ)
    (hlr : l ≤ r) (hD : ∀ x, |z (F x) - z x| ≤ D) (hK : 0 ≤ K)
    (h0 : ∀ n t, t ∈ Icc l r → z (velocity F γ n t) ≠ 0)
    (hcone : ∀ n t, t ∈ Icc l r → ‖velocity F γ n t‖ ≤ K * |z (velocity F γ n t)|)
    (n : ℕ) :
    (∫ t in Icc l r, ‖velocity F γ n t‖) ≤ K * (|z (γ r) - z (γ l)| + 2 * D * n) := by
  refine (length_le_span hlr (fun t _ => hasDerivAt_curve hf hg n t)
    (continuous_velocity hf hg n).continuousOn (h0 n) hK (hcone n)).trans ?_
  exact mul_le_mul_of_nonneg_left (span hD (γ r) (γ l) n) hK

end InvariantGraphs.CenterArc
