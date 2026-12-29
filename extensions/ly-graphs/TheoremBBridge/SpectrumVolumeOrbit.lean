import TheoremBBridge.SpectrumVolumePure
import PesinBridge.DProjective

/-!
# Moving coordinates for the derivative along one orbit

The linear cocycle in the projective calculation may be expressed in
any coordinates with subexponential distortion. A one-step chain rule
suffices to transfer its actual rates to and from the tangent fibers.
-/

open MeasureTheory Filter Manifold Bundle Set ErgodicTheory
open RenormalisationCLT.Pesin SmoothDynamics.Frame SmoothDynamics.GrowthTransport
open InvariantGraphs.CenterProjective InvariantGraphs.ExampleVertical InvariantGraphs.ExampleProjective
open scoped Topology ContDiff

namespace LedrappierYoung

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "TX(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

/-- The moving coordinates may be chosen separately on each orbit. -/
structure DerivativeOrbit (d : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace E(d) M]
    [RiemannianBundle TX(d,M)] {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : M → M) (x : M) (A : ℕ → W ≃L[ℝ] W) where
  coord : ∀ n, W ≃L[ℝ] TangentSpace I(d) (f^[n] x)
  step : ∀ n w, mfderiv I(d) I(d) f (f^[n] x) (coord n w) = coord (n+1) (A n w)
  distortion : ∃ K : ℕ → ℝ, HasRate K 0 ∧ ∀ n, 0 < K n ∧
    ∀ w, ‖w‖ / K n ≤ ‖coord n w‖ ∧ ‖coord n w‖ ≤ K n * ‖w‖

namespace DerivativeOrbit

variable {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace E(d) M]
    [RiemannianBundle TX(d,M)] {f : M → M} {x : M}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {A : ℕ → W ≃L[ℝ] W} {e : ℕ → H ≃L[ℝ] W} {fac : ℕ → Fin 3 → ℝ}

/-- Isometric frames automatically meet the distortion condition. -/
noncomputable def of_isometry (q : ∀ n, W ≃ₗᵢ[ℝ] TangentSpace I(d) (f^[n] x))
    (hs : ∀ n w, mfderiv I(d) I(d) f (f^[n] x) (q n w) = q (n+1) (A n w)) :
    DerivativeOrbit d f x A where
  coord n := (q n).toContinuousLinearEquiv
  step := hs
  distortion := by
    refine ⟨fun _ => 1, hasRate_const one_pos, fun n => ⟨one_pos, fun w => ?_⟩⟩
    rw [div_one, one_mul]
    exact ⟨((q n).norm_map w).symm.le, ((q n).norm_map w).le⟩

theorem forward_eq (D : DerivativeOrbit d f x A) (hf : ContMDiff I(d) I(d) 1 f)
    (w : W) (n : ℕ) :
    mfderiv I(d) I(d) (f^[n]) x (D.coord 0 w) = D.coord n (forward A n w) := by
  induction n with
  | zero =>
    rw [Function.iterate_zero, mfderiv_id]
    rfl
  | succ n ih =>
    rw [Function.iterate_succ', mfderiv_comp x (hf.mdifferentiable one_ne_zero _)
      ((hf.iterate n).mdifferentiable one_ne_zero _)]
    exact (congrArg (mfderiv I(d) I(d) f (f^[n] x)) ih).trans (D.step n _)

theorem rate_iff (D : DerivativeOrbit d f x A) (hf : ContMDiff I(d) I(d) 1 f)
    (w : W) (r : ℝ) :
    HasRate (fun n => ‖forward A n w‖) r ↔ HasRate (tangentNorm d f x (D.coord 0 w)) r := by
  obtain ⟨K, hK, hb⟩ := D.distortion
  have hn (n : ℕ) : tangentNorm d f x (D.coord 0 w) n = ‖D.coord n (forward A n w)‖ :=
    congrArg norm (D.forward_eq hf w n)
  constructor
  · intro h
    refine rate_of_sandwich h hK (.of_forall fun n => ?_) (.of_forall fun n => ?_)
    · rw [hn]
      exact ((hb n).2 _).1
    · rw [hn]
      exact ((hb n).2 _).2
  · intro h
    refine rate_of_sandwich h hK (.of_forall fun n => ?_) (.of_forall fun n => ?_)
    · rw [hn]
      exact (div_le_iff₀' (hb n).1).mpr ((hb n).2 _).2
    · rw [hn]
      exact (div_le_iff₀' (hb n).1).mp ((hb n).2 _).1

/-- Identify each of the rates carried by the projective frame as an
actual base exponent at the same point. -/
theorem exponent {M : Type} [MetricSpace M] [ChartedSpace E(d) M]
    [RiemannianBundle TX(d,M)] {f : M → M} {x : M}
    (D : DerivativeOrbit d f x A) (hf : ContMDiff I(d) I(d) 1 f)
    (h : InvariantFrame A e fac) {i : Fin 3} {r : ℝ} (hr : LineRate A e i r) :
    r ∈ exponentsAt I(d) f x := by
  have hw : e 0 (axis i) ≠ 0 := norm_ne_zero_iff.mp (by rw [h.unit]; exact one_ne_zero)
  exact ⟨D.coord 0 _, (D.coord 0).map_ne_zero_iff.mpr hw, ((D.rate_iff hf _ _).mp hr).2⟩

end DerivativeOrbit

variable {d : ℕ} {M : Type} [MetricSpace M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    [ChartedSpace E(d) M] [IsManifold I(d) ∞ M] [RiemannianBundle TX(d,M)]
    [IsContMDiffRiemannianBundle I(d) ∞ E(d) TX(d,M)] {α : ℝ} {μ : Measure M}
    [IsProbabilityMeasure μ] {L : ∀ x : M, Submodule ℝ (TangentSpace I(d) x)}

/-- Conversely, one alignment at time zero suffices to get the required
projective line rate from an invariant line on the base. -/
theorem InvariantTangentLine.ae_frame_rate (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : C1PlusHolderDiffeo I(d) M α) (he : Ergodic f μ) (h : InvariantTangentLine d f L) :
    ∀ᵐ x ∂μ, ∀ {A : ℕ → W ≃L[ℝ] W} {e : ℕ → H ≃L[ℝ] W} {fac : ℕ → Fin 3 → ℝ},
      InvariantFrame A e fac → ∀ (D : DerivativeOrbit d f x A) (i : Fin 3),
      D.coord 0 (e 0 (axis i)) ∈ L x → LineRate A e i (lineExponent d μ f L) := by
  filter_upwards [h.ae_line_rate f he] with x hx A e fac hframe D i hi
  have hw : e 0 (axis i) ≠ 0 := norm_ne_zero_iff.mp (by rw [hframe.unit]; exact one_ne_zero)
  exact (D.rate_iff f.holder.1 _ _).mpr (hx _ hi ((D.coord 0).map_ne_zero_iff.mpr hw))

end LedrappierYoung
