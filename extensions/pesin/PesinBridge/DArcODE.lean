module

public import PesinBridge.DArcPatch
public import SmoothDynamics.IntervalVelocity

/-!
# Failure of a uniform Lipschitz estimate on the transverse slope

The argument with the ODE is adapted from SWFlow in the JZM 2612.0001
project. Only a family of solutions over a rectangle is needed.
We derive a contradiction for a uniform slope estimate from the
lifted-arc obstruction, with no assumptions on periodicity or the
absolute continuity of a center foliation.
-/

@[expose] public section

open MeasureTheory Set Filter Metric Real
open scoped NNReal

namespace InvariantGraphs.CenterArc

/-- Local solutions of the planar ODE. Existence alone suffices.
Neither uniqueness nor measurability in the initial point is needed. -/
structure Flow (g : ℝ → ℝ → ℝ) (W : Set (ℝ × ℝ)) where
  A : Set ℝ
  measA : MeasurableSet A
  interval : ∃ l r : ℝ, l < r ∧ Icc l r ⊆ A
  T : ℝ
  time : 0 < T
  flow : ℝ → ℝ → ℝ
  start : ∀ y ∈ A, flow y 0 = y
  stays : ∀ y ∈ A, ∀ t ∈ Icc 0 T, (t,flow y t) ∈ W
  ode : ∀ y ∈ A, ∀ t ∈ Icc 0 T, HasDerivAt (flow y) (g t (flow y t)) t
  K : ℝ
  Kpos : 0 ≤ K
  speed : ∀ y ∈ A, ∀ t ∈ Icc 0 T, |g t (flow y t)| ≤ K

variable {g : ℝ → ℝ → ℝ} {W : Set (ℝ × ℝ)}

namespace Flow

/-- Forward Grönwall in the initial ordinate and the mean value
inequality in time yield a joint Lipschitz estimate. -/
theorem lipschitz (D : Flow g W) {L : ℝ≥0}
    (hL : ∀ t, LipschitzOnWith L (g t) {y | (t,y) ∈ W}) :
    ∃ C : ℝ≥0, LipschitzOnWith C (fun p : ℝ × ℝ => (p.2, D.flow p.1 p.2))
      (D.A ×ˢ Icc 0 D.T) := by
  have hk := D.Kpos
  refine ⟨⟨1 + exp (L * D.T) + D.K, by positivity⟩,
    lipschitzOnWith_iff_dist_le_mul.mpr ?_⟩
  rintro ⟨y,t⟩ ⟨hy, ht⟩ ⟨z,s⟩ ⟨hz, hs⟩
  have ha : dist (D.flow y 0) (D.flow z 0) ≤ dist y z := by rw [D.start _ hy, D.start _ hz]
  have hc : ∀ u ∈ D.A, ContinuousOn (D.flow u) (Icc 0 D.T) :=
    fun u hu τ hτ => (D.ode u hu τ hτ).continuousAt.continuousWithinAt
  have hh := dist_le_of_trajectories_ODE_of_mem (fun u _ => hL u) (hc y hy)
    (fun u hu => (D.ode _ hy u (Ico_subset_Icc_self hu)).hasDerivWithinAt)
    (fun u hu => D.stays _ hy u (Ico_subset_Icc_self hu)) (hc z hz)
    (fun u hu => (D.ode _ hz u (Ico_subset_Icc_self hu)).hasDerivWithinAt)
    (fun u hu => D.stays _ hz u (Ico_subset_Icc_self hu)) ha t ht
  rw [sub_zero] at hh
  have ht' : dist (D.flow z t) (D.flow z s) ≤ D.K * dist t s := by
    rw [dist_eq_norm, dist_eq_norm]
    exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun u => g u (D.flow z u))
      (fun u hu => (D.ode _ hz u hu).hasDerivWithinAt)
      (fun u hu => by rw [Real.norm_eq_abs]; exact D.speed _ hz _ hu)
      (convex_Icc _ _) hs ht
  let d := max (dist y z) (dist t s)
  have hd : 0 ≤ d := le_trans dist_nonneg (le_max_left _ _)
  have hts : dist t s ≤ d := le_max_right _ _
  have hh' : dist (D.flow y t) (D.flow z t) ≤ d * exp (L * D.T) :=
    hh.trans (mul_le_mul (le_max_left _ _)
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 L.coe_nonneg)) (exp_pos _).le hd)
  rw [Prod.dist_eq, Prod.dist_eq]
  change max (dist t s) (dist (D.flow y t) (D.flow z s)) ≤
    (1 + exp (L * D.T) + D.K) * d
  have hkt := mul_le_mul_of_nonneg_left hts hk
  have hn := mul_nonneg hk hd
  have hp := mul_nonneg (exp_pos (L * D.T)).le hd
  refine max_le ?_ ((dist_triangle _ (D.flow z t) _).trans ?_)
  · linarith
  · linarith

variable {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace X]
    {F : V → V} {z : V →L[ℝ] ℝ} {D K : ℝ}
    {proj : V → X} {f : X → X} {e : X → V} {d : X → ℝ}
    {chart : ℝ × ℝ → X} {P : Flow g W}

/-- The chart has the ambient positive exponent property at almost
every parameter and the given solutions lift to regular center arcs. -/
structure Typical (P : Flow g W) (chart : ℝ × ℝ → X)
    (proj : V → X) (e : X → V) (f : X → X) (d : X → ℝ) : Prop where
  measurable : Measurable chart
  typical : ∀ᵐ p ∂volume, p ∈ W → chart p ∈ positiveSet f d
  arcs : ∀ y ∈ P.A, ∃ γ : ℝ → V, ContDiff ℝ 1 γ ∧ Tangent proj e γ 0 P.T ∧
    ∀ t ∈ Icc 0 P.T, proj (γ t) = chart (t,P.flow y t)

/-- A pointwise bound with constants depending on the ordinate does not
by itself supply the uniform estimate needed by Grönwall. -/
theorem Typical.not_vertical (hP : P.Typical chart proj e f d)
    (h : InvariantLine F proj f e d) (hf : Measurable f) (hd : Measurable d)
    (hD : ∀ p, |z (F p) - z p| ≤ D) (hK : 0 ≤ K)
    (hcone : ∀ x, 1 ≤ K * |z (e x)|) (L : ℝ≥0) :
    ¬ ∀ t, LipschitzOnWith L (g t) {y | (t,y) ∈ W} := by
  intro hL
  obtain ⟨C,hC⟩ := P.lipschitz hL
  exact h.not_lipschitz (P := fun p : ℝ × ℝ => (p.2,P.flow p.1 p.2))
    hf hd hP.measurable hD hK hcone P.measA P.interval P.time P.start
    (fun _ _ _ _ => rfl) hP.arcs (fun _ hp => P.stays _ hp.1 _ hp.2) hP.typical C hC

end Flow

end InvariantGraphs.CenterArc
