module

public import Billiards.RayTest
public import Billiards.Brackets
public import Billiards.Oracle

/-!
# Uniform computation of the radial solution on a dense grid

The defining function is required only on dyadic radii at dyadic
angles. The nonzero radial derivative is never numerically inverted.
-/

@[expose] public section
noncomputable section
namespace Billiards.Polar
open Rounding Optics Effective
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : E → ℝ} {f : Frame E}

def PolarSamples (f : Frame E) (F : E → ℝ) : Prop :=
  Names (fun z : Number × Number ↦ F (real z.2 • direction f (real z.1)))

theorem radius_sampled (h : Positive F) (h₀ : F 0 < 1)
    (hs : PolarSamples f F) {r : ℝ → ℝ} (hp : ∀ t, 0 < r t)
    (he : ∀ t, F (curve f r t) = 1) :
    Sampled r := by
  let L (x : Number) (b : ℝ) := F (b • direction f (real x))
  have ht (x : Number) (b : ℝ) (hb : 0 ≤ b) :
      (L x b < 1 ↔ b < r (real x)) ∧ (1 < L x b ↔ r (real x) < b) :=
    radial_tests h h₀ (hp _) (he (real x)) hb
  exact crossing (fun x ↦ hp (real x)) L (fun x b hb ↦ (ht x b hb).1)
    (fun x b hb ↦ (ht x b hb).2) hs

theorem smooth_radius (h : Positive F) (h₀ : F 0 < 1)
    (hs : PolarSamples f F) {r : ℝ → ℝ} (hp : ∀ t, 0 < r t)
    (hr : ContDiff ℝ ∞ r) (he : ∀ t, F (curve f r t) = 1)
    (hb : Majorized r) : SmoothName r :=
  from_samples hr (radius_sampled h h₀ hs hp he) hb

end Billiards.Polar
