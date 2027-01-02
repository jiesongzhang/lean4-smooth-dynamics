module

public import Billiards.EntropyOval
public import Billiards.OpticsParabola
public import Billiards.Simulation

/-!
# Geometric data of a reflected polygon

The vertices start and end at the sides. The section points are not
included. Thus n is the number of nonhorizontal legs, and the internal
vertices are on the two caps. The horizontal input and output velocities
are included in the reflection condition.
-/

@[expose] public section

noncomputable section
namespace Billiards.Flow

open Entropy Optics
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def incoming (f : Frame E) (P : ℕ → E) (i : ℕ) : E :=
  if i = 0 then -f.H else dir (P i - P (i-1))

def outgoing (f : Frame E) (P : ℕ → E) (n i : ℕ) : E :=
  if i = n then -f.H else dir (P (i+1) - P i)

structure Polygon (O : Oval E) (f : Frame E) (n : ℕ) (y z : ℝ) (P : ℕ → E) : Prop where
  count : 2 ≤ n
  left : ∃ a : ℝ, a ≤ -3/4 ∧ P 0 = f.coord a y
  right : ∃ b : ℝ, 3/4 ≤ b ∧ P n = f.coord b z
  cap : ∀ i : ℕ, 0 < i → i < n → ‖P i - f.V‖ ≤ 1/64 ∨ ‖P i + f.V‖ ≤ 1/64
  boundary : ∀ i : ℕ, i ≤ n → P i ∈ frontier O.body
  separation : ∀ i : ℕ, i < n → (1:ℝ)/2 ≤ dist (P i) (P (i+1))
  reflects : ∀ i : ℕ, i ≤ n →
    bounce (incoming f P i) (O.normal (P i)) = outgoing f P n i

end Billiards.Flow
