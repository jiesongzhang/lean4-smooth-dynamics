import PesinBridge.OrbitWindow

/-!
# Finite return charts for transverse comparisons

A chart is needed only up to the return time. Its anchor is allowed
to differ from the center. The endpoint estimate uses regularity at the
return time, whereas estimates for points on one plaque use regularity
at the initial time.
-/

open Set Metric Filter MeasureTheory
open RenormalisationCLT.Pesin.Maldonado
open InvariantGraphs

namespace SmoothDynamics.Pesin

variable {X : Type} [MetricSpace X] {f : X ≃ X} {du ds : ℕ}
    {a b K δ β t s R B : ℝ} {n : ℕ} {x y z : X}
    {D : Set X} {e : X → Coord du ds}

/-- Coordinate data near a finite orbit, with a common transverse readout.
The fourth estimate also controls all potential source neighbors of the
finite-time comparison, even if they are outside the selected plaque. -/
structure ReturnChart (f : X ≃ X) (D : Set X) (e : X → Coord du ds)
    (a b K δ β t s R B : ℝ) (n : ℕ) (x : X) where
  S : GapSequence du ds a b K δ
  beta : S.β = β
  A : Coord du ds →L[ℝ] Coord du ds
  v : Coord du ds
  near : ‖A - ContinuousLinearMap.id ℝ (Coord du ds)‖ ≤ 1 / 4
  p : X → Coord du ds
  read : ∀ y, OrbitWindow f t R n x y → A (p y) + v = e y
  upper : ∀ y, OrbitWindow f t R n x y → ∀ i ≤ n,
    dist (f.symm^[i] x) (f.symm^[i] y) ≤ B * ‖S.past (p x) i - S.past (p y) i‖
  terminal : ∀ y, OrbitWindow f t R n x y →
    ‖S.past (p x) n - S.past (p y) n‖ ≤ B * dist (f.symm^[n] x) (f.symm^[n] y)
  track : ∀ y z, OrbitWindow f t R n x y → OrbitWindow f t R n x z →
    ∀ H ≥ (0 : ℝ), z ∈ Tube f s H y → S.Tracks t (B * H) n (p z) (p y)
  realize : ∀ y, OrbitWindow f t R n x y → ∀ G ∈ Icc (0 : ℝ) R, ∀ q, S.Tracks t G n q (p y) →
    ∃ z ∈ D, A q + v = e z ∧ OrbitWindow f t (B * G) n y z

end SmoothDynamics.Pesin
