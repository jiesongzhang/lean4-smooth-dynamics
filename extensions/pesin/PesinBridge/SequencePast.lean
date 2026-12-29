import PesinBridge.GapSequence

/-!
# Backward iteration in an orbit of chart maps
-/
open Set Metric Filter MeasureTheory
open scoped ContDiff NNReal
open RenormalisationCLT.Pesin.Maldonado

noncomputable section

namespace SmoothDynamics.Pesin

variable {du ds : ℕ} {a b K δ σ : ℝ}

namespace GapSequence

variable (S : GapSequence du ds a b K δ)

/-- Coordinates of a point at time zero pulled back through the chart sequence. -/
def past (p : Coord du ds) : ℕ → Coord du ds
  | 0 => p
  | n+1 => (S.F (-((n+1 : ℕ) : ℤ))).symm (past p n)

theorem past_step (p : Coord du ds) (n : ℕ) :
    S.F (-((n+1 : ℕ) : ℤ)) (S.past p (n+1)) = S.past p n := by
  rw [past, Homeomorph.apply_symm_apply]

/-- Finite backward approach, allowing equality at the terminal rate. -/
def Tracks (t D : ℝ) (n : ℕ) (p q : Coord du ds) : Prop :=
  ∀ i ≤ n, ‖S.past p i - S.past q i‖ ≤ D * Real.exp (-t * i)

end GapSequence

end SmoothDynamics.Pesin
