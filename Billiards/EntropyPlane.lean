module

public import Billiards.EntropyTangent

/-! # Concrete planar coordinates -/

@[expose] public section

noncomputable section
namespace Billiards.Entropy

open Billiards.Optics
open scoped InnerProductSpace

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def standardFrame : Frame Plane where
  H := EuclideanSpace.single 0 1
  V := EuclideanSpace.single 1 1
  h_unit := by simp
  v_unit := by simp
  orth := by simp [EuclideanSpace.inner_single_left, PiLp.single_apply]

theorem standardFrame_full : Full standardFrame := by
  intro x
  ext i
  fin_cases i <;> simp [standardFrame, EuclideanSpace.inner_single_right, PiLp.single_apply]

theorem standardFrame_coordinates (x y : ℝ) :
    standardFrame.coord x y 0 = x ∧ standardFrame.coord x y 1 = y := by
  simp [Frame.coord, standardFrame, PiLp.single_apply]

theorem Full.coordinate_roundtrip {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : Frame E} (h : Full f) (p : E) :
    f.coord ⟪p,f.H⟫_ℝ ⟪p,f.V⟫_ℝ = p := (h p).symm

end Billiards.Entropy
