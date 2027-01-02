module

public import Billiards.OpticsLocal
public import Billiards.Paired

@[expose] public section

/-!
# Interface for placing the optical branches on the two sides

The coefficient K and graphs A,B are fixed before choosing either
the matching or the collision count. The number of cap reflections
is 2*(M+(l i)^2), so the final index in a path is one less.
-/

noncomputable section

open Set
open scoped ContDiff

namespace Billiards.Optics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Reference graphs in physical height coordinates. -/
structure ReferenceArcs (A B : ℝ → ℝ) (δ : ℝ) : Prop where
  left_zero : A 0 = -1
  right_zero : B 0 = 1
  left_smooth : ∀ y, |y| ≤ 2*δ → ContDiffAt ℝ ∞ A y
  right_smooth : ∀ y, |y| ≤ 2*δ → ContDiffAt ℝ ∞ B y
  left_slope : ∀ y, |y| ≤ 2*δ → |deriv A y| < 1/2
  right_slope : ∀ y, |y| ≤ 2*δ → |deriv B y| < 1/2
  left_curvature : ∀ y, |y| ≤ 2*δ → 1/4 < deriv (deriv A) y
  right_curvature : ∀ y, |y| ≤ 2*δ → deriv (deriv B) y < -1/4

/-- Beam and normalized error disks at every branch of a matching. -/
def Branches (f : Frame E) (ρ : ℝ) (A B : ℝ → ℝ) (K : ℝ)
    {ι : Type} (W : Coding.Matching ι) (l : ι → ℕ) (M : ℕ) : Prop :=
  ∃ F G : ι → ℂ → ℂ,
    Gluing.Paired W F G K M l ∧
    ∀ i, ∃ v : Window,
      v.a = ((W.src i).left,(W.dst i).left) ∧
      v.b = ((W.src i).width,(W.dst i).width) ∧
      f.Beam ρ (2*(M+(l i)^2)-1) v
        (fun y => A y + Gluing.errorAt (W.src i) (F i) y)
        (fun z => B z + Gluing.errorAt (W.dst i) (G i) z)

/-- One set of reference sides can be used on every smaller strip. -/
def Supply (f : Frame E) (ρ : ℝ) : Prop :=
  ∃ (A B : ℝ → ℝ) (K τ : ℝ), 0 < K ∧ 0 < τ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ τ →
    ReferenceArcs A B δ ∧
    ∀ {ι : Type} (W : Coding.Matching ι),
      (∀ i, (W.src i).enlarged ⊆ Ioo (-δ) δ ∧ (W.dst i).enlarged ⊆ Ioo (-δ) δ) →
      ∀ (l : ι → ℕ) (M : ℕ), 1 ≤ M → Branches f ρ A B K W l M

end Billiards.Optics
