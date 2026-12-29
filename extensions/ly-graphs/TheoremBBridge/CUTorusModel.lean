import TheoremBBridge.CUTorusMetric
import TheoremBBridge.FlatQuotient

/-!
# Static base of the perturbation theorem

The circle product with its path metric and the Euclidean covering map
now instantiate the isometric frame and flat quotient. Given a hyperbolic
integer block we also supply its linear model with the full eigendata.
-/

open Manifold Set Filter Bundle
open scoped Topology Manifold ContDiff
open LedrappierYoung.Vertical

namespace LedrappierYoung.StrongArc.Cone.FlatTorus

noncomputable section

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "TorusI" => 𝓘(ℝ,E)

def frame : SmoothFrame 3 Space E where
  q := isometry
  section_smooth w := (section_smooth w).of_le (by decide)
  inverse_smooth := inverse_smooth.of_le (by decide)

def cover : FlatQuotient frame where
  proj := proj
  regular := smooth_proj.of_le (by decide)
  differential := proj_deriv
  at_zero := local_proj 0
  difference := smooth_sub.of_le (by decide)

/-- There are no unspecified base, covering, or spectral data in this
statement. Only the integral block and its hyperbolicity test are inputs. -/
theorem data (A : HyperbolicBlock) :
    (∀ w, cover.proj w = 0 ↔ cover.proj (A.model periods w) = 0) ∧
    ∃ (b : Coeff ≃L[ℝ] E) (r : Fin 3 → ℝ),
      (∀ i, A.model periods (column b i) = r i • column b i) ∧
      (∀ i, ‖column b i‖ = 1) ∧ |r 0| < 1 ∧ r 1 = 1 ∧ 1 < |r 2| :=
  A.model_data periods proj proj_period

end
end LedrappierYoung.StrongArc.Cone.FlatTorus
