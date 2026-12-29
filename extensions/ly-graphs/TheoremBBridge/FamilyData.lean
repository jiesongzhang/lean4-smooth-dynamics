import TheoremBBridge.ExampleGlobal
import TheoremBBridge.ExampleAmbient
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Toral automorphisms and integral Fourier modes in §6

We normalize the speed along the expanding eigenline so that the
forcing on the orbit of zero is cos(π t). This normalization works
for every nonorthogonal integral frequency, with either sign.
-/

open Set Filter Topology Real Manifold
open scoped ContDiff Manifold
open InvariantGraphs InvariantGraphs.ExampleCat InvariantGraphs.ExampleProjective
open InvariantGraphs.ExampleVertical
open LedrappierYoung.CatModel

namespace LedrappierYoung.Fourier
noncomputable section

abbrev ToralGL := Matrix.GeneralLinearGroup (Fin 2) ℤ
abbrev Vec := Fin 2 → ℝ
abbrev Mode := Fin 2 → ℤ

def act (A : ToralGL) (x : X) : X :=
  (A.val 0 0 • x.1 + A.val 0 1 • x.2, A.val 1 0 • x.1 + A.val 1 1 • x.2)

def phase (k : Mode) (x : X) : UnitAddCircle := k 0 • x.1 + k 1 • x.2

def forcing (k : Mode) (x : X) : ℝ := period.lift (phase k x)

def frequency (k : Mode) (v : Vec) := (k 0 : ℝ) * v 0 + (k 1 : ℝ) * v 1

def orbit (v : Vec) (t : ℝ) (x : X) : X :=
  (x.1 + ((v 0 * t : ℝ) : UnitAddCircle),x.2 + ((v 1 * t : ℝ) : UnitAddCircle))

def Eigen (A : ToralGL) (l : ℝ) (v : Vec) : Prop :=
  ∀ i, (A.val i 0 : ℝ) * v 0 + (A.val i 1 : ℝ) * v 1 = l * v i

structure Data where
  A : ToralGL
  k : Mode
  l : ℝ
  v : Vec
  expanding : 1 < l
  eigen : Eigen A l v
  normal : frequency k v = 1/2

def normalize (A : ToralGL) (k : Mode) (l : ℝ) (v : Vec) (hl : 1 < l)
    (he : Eigen A l v) (hk : frequency k v ≠ 0) : Data where
  A := A
  k := k
  l := l
  v := fun i => v i / (2 * frequency k v)
  expanding := hl
  eigen := by
    intro i
    simp only [← mul_div_assoc,← add_div,he i]
  normal := by
    change (k 0 : ℝ) * (v 0 / _) + (k 1 : ℝ) * (v 1 / _) = _
    rw [← mul_div_assoc,← mul_div_assoc,← add_div]
    change frequency k v / (2 * frequency k v) = 1 / 2
    field_simp

end
end LedrappierYoung.Fourier
