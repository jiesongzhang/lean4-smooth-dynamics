import TheoremBBridge.FamilyTorus
import TheoremBBridge.FamilyDense

/-!
# Smooth extensions and invariant sections for the Fourier family

The two examples use the same toral automorphism and differ in the
axis on which the forcing acts. The ambient projective plane includes
the line at infinity.
-/

open Set Filter Topology Real Manifold
open scoped ContDiff Manifold
open InvariantGraphs InvariantGraphs.ExampleCat InvariantGraphs.ExampleProjective
open InvariantGraphs.ExampleVertical
open LedrappierYoung.CatModel

namespace LedrappierYoung.Fourier
noncomputable section

local notation "R" => 𝓘(ℝ,ℝ)
local notation "BaseI" => (ModelWithCorners.prod R R)
local notation "TotalI" => (ModelWithCorners.prod BaseI 𝓘(ℝ,RealPlane.U))

variable {a b c : ℝ}

def value (d : Data) (c : ℝ) := ScalarExample.graph (base d.A) (forcing d.k) c

def ratio (d : Data) (c : ℝ) := log c / log d.l

def lift (d : Data) (i : Bool) (c : ℝ) (x : X) : X × Plane :=
  (x,embed (axis i (value d c x)))

def extension (d : Data) (ha : 1 < a) (hb : 1 < b) (i : Bool) :
    X × Plane ≃ₜ X × Plane :=
  skew ha hb (base d.A) ((continuous_axis i).comp (Fourier.smooth_forcing d.k).continuous)

theorem continuous_value (d : Data) (hc : 1 < c) : Continuous (value d c) :=
  ScalarExample.continuous_graph hc (forcing_bound d.k) (base d.A).continuous
    (Fourier.smooth_forcing d.k).continuous

theorem val_invariant (d : Data) (hc : 1 < c) (x : X) :
    value d c (base d.A x) = c * value d c x + forcing d.k x :=
  ScalarExample.invariant hc (forcing_bound d.k) x

theorem continuous_lift (d : Data) (i : Bool) (hc : 1 < c) : Continuous (lift d i c) :=
  continuous_id.prodMk (continuous_embed.comp ((continuous_axis i).comp (continuous_value d hc)))

theorem invariant_lift (d : Data) (ha : 1 < a) (hb : 1 < b) (i : Bool) (x : X) :
    extension d ha hb i (lift d i (if i then b else a) x) =
      lift d i (if i then b else a) (base d.A x) := by
  unfold lift extension
  rw [skew_embed]
  cases i
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [val_invariant d ha]
    simp [axis,step]
  · simp only [↓reduceIte]
    rw [val_invariant d hb]
    simp [axis,step]

theorem smooth_extension (d : Data) (ha : 1 < a) (hb : 1 < b) (i : Bool) :
    ContMDiff TotalI TotalI ∞ (extension d ha hb i) := by
  intro z
  have h₁ : ContMDiffAt TotalI BaseI ∞ Prod.fst z := contMDiffAt_fst
  have h₂ : ContMDiffAt TotalI 𝓘(ℝ,RealPlane.U) ∞ Prod.snd z := contMDiffAt_snd
  have hp := ((contMDiff_iff_contDiff.mpr (smooth_axis i)).comp (Fourier.smooth_forcing d.k) _).comp z h₁
  exact ((smooth_base d.A _).comp z h₁).prodMk (smooth_action ha hb hp h₂)

theorem smooth_extension_symm (d : Data) (ha : 1 < a) (hb : 1 < b) (i : Bool) :
    ContMDiff TotalI TotalI ∞ (extension d ha hb i).symm := by
  intro z
  have h₁ : ContMDiffAt TotalI BaseI ∞ Prod.fst z := contMDiffAt_fst
  have h₂ : ContMDiffAt TotalI 𝓘(ℝ,RealPlane.U) ∞ Prod.snd z := contMDiffAt_snd
  have ht := (smooth_base_symm d.A _).comp z h₁
  have hp := ((contMDiff_iff_contDiff.mpr (smooth_axis i)).comp (Fourier.smooth_forcing d.k) _).comp z ht
  exact ht.prodMk (smooth_action_symm ha hb hp h₂)

def diffeomorphism (d : Data) (ha : 1 < a) (hb : 1 < b) (i : Bool) :
    (X × Plane) ≃ₘ^∞⟮TotalI, TotalI⟯ (X × Plane) where
  toEquiv := (extension d ha hb i).toEquiv
  contMDiff_toFun := smooth_extension d ha hb i
  contMDiff_invFun := smooth_extension_symm d ha hb i

end
end LedrappierYoung.Fourier
