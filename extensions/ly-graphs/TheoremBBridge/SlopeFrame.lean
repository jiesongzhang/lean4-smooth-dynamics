import TheoremBBridge.SlopeChart

/-!
# Matching the reference products with the moving frame

The products are the very norms used in the center-orbit statement.
A scalar agreement of the one-step absolute factors suffices, even
when the signs or the coordinate frames are chosen differently.
-/

open Filter Set InvariantGraphs.CenterProjective InvariantGraphs.ExampleVertical
open InvariantGraphs.ExampleProjective InvariantGraphs.DOscillation

namespace LedrappierYoung.StrongArc

noncomputable section

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {X Z : Type} [MetricSpace X] [MetricSpace Z] {E : X → H ≃L[ℝ] W}
    {f : X ≃ X} {A : X → W ≃L[ℝ] W} {d : X → Fin 3 → ℝ} {line : X → Z}
    {x : X} {A' : ℕ → W ≃L[ℝ] W} {e : ℕ → H ≃L[ℝ] W} {fac : ℕ → Fin 3 → ℝ}

def growth (A' : ℕ → W ≃L[ℝ] W) (e : ℕ → H ≃L[ℝ] W) (i : Fin 3) (n : ℕ) :=
  ‖forward A' n (e 0 (axis i))‖

theorem growth_step (h : InvariantFrame A' e fac) (i : Fin 3) (n : ℕ) :
    growth A' e i (n+1) = growth A' e i n * |fac n i| := by
  rw [growth, growth, h.coeff_norm, h.coeff_norm, coeff, coeff, Finset.prod_range_succ, abs_mul]

namespace Motion

theorem frame (P : Motion f A E d) (x : X) :
    InvariantFrame (fun i => A (f^[i] x)) (fun i => E (f^[i] x)) (fun i => d (f^[i] x)) := by
  refine ⟨fun _ _ => P.unit _ _, fun i j => ?_⟩
  rw [Function.iterate_succ_apply']
  exact P.step _ j

theorem products (P : Motion f A E d) (h : InvariantFrame A' e fac)
    (hu : ∀ i, |fac i 2| = |d (f^[i] x) 2|) (hv : ∀ i, |fac i 1| = |d (f^[i] x) 1|) :
    Products f x (fun y => |d y 2|) (fun y => |d y 1|) (growth A' e 2) (growth A' e 1) := by
  refine ⟨P.fast, fun y => P.hm.trans_le (P.center y), P.dominated, h.unit 0 2, h.unit 0 1,
    fun n => ?_, fun n => ?_⟩
  · rw [growth_step h, hu n]
  · rw [growth_step h, hv n]

theorem comparisons (P : Motion f A E d) (C : AngleComparison E line)
    (hl : UniformContinuous line) (h : InvariantFrame A' e fac)
    (hu : ∀ i, |fac i 2| = |d (f^[i] x) 2|) (hv : ∀ i, |fac i 1| = |d (f^[i] x) 1|)
    {arc : X → ℝ → X} {t R η : ℝ} {G : Set X} {b : TrackingBounds}
    (T : Tracking f arc t G b R η x (growth A' e 2) (growth A' e 1))
    (hR : 0 < R) (hη : 0 < η) (hrho : b.B * R ≤ (P.chart C hl).ρ)
    (heta : b.B * η ≤ (P.chart C hl).ρ) :
    SlopeComparisons f t line arc G ((P.chart C hl).params b) R x
      (fun n => ‖forward A' n (e 0 (axis 2))‖) (fun n => ‖forward A' n (e 0 (axis 1))‖) :=
  (P.chart C hl).comparisons (P.products h hu hv) T hR hη hrho heta

end Motion

end

end LedrappierYoung.StrongArc
