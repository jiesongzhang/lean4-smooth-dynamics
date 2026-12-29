import TheoremBBridge.FamilyFlags
import TheoremBBridge.FamilyMeasure
import TheoremBBridge.FamilyHolderSharp

/-!
# The two examples of §6 for arbitrary expanding integral data

The normalized vector changes only the speed of the unstable line.
The free coordinates in each fast leaf, the sharp pointwise exponent
and the dimension bounds are conclusions about the global metric.
-/

open MeasureTheory SmoothDynamics.GraphDimension SmoothDynamics.GraphPacking
open scoped ENNReal NNReal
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

structure Properties (d : Data) (i : Bool) (a b c : ℝ)
    (F : X × Plane ≃ₜ X × Plane) (g : X → X × Plane) : Prop where
  smooth : ContMDiff TotalI TotalI ∞ F
  inverse : ContMDiff TotalI TotalI ∞ F.symm
  projection : ∀ z, (F z).1 = base d.A z.1
  continuous : Continuous g
  right_inverse : ∀ x, (g x).1 = x
  compact_chart : ∃ K : Set V, IsCompact K ∧ ∀ x, (g x).2 ∈ embed '' K
  invariant : ∀ x, F (g x) = g (base d.A x)
  vertical : ∀ x, fiberRates F x (coords (g x).2) = {log a, log b}
  probability : HaarGraph F g
  origin : ∀ n : ℕ, 2 * c⁻¹ * c⁻¹ ^ n ≤ value d c (orbit d.v (d.l⁻¹ ^ n) 0) - value d c 0
  powers : ∃ K C : ℝ, 0 < K ∧ 0 < C ∧ ∀ x : X, ∀ r : ℝ, 0 < r → r ≤ 1 →
    K * r ^ ratio d c ≤ osc d g x r ∧ osc d g x r ≤ C * r ^ ratio d c
  exponent : ∀ x, Tendsto (fun r => log (osc d g x r) / log r) (𝓝[>] 0) (𝓝 (ratio d c))
  holder : ∀ β : ℝ≥0, (∃ C, HolderWith C β g) ↔ (β : ℝ) ≤ ratio d c
  pointwise : ∀ x : X, ∀ β : ℝ≥0, (∃ C : ℝ, ∀ᶠ y in 𝓝 x,
    dist (g y) (g x) ≤ C * dist y x ^ (β : ℝ)) ↔ (β : ℝ) ≤ ratio d c
  failure : ∀ x : X, ∀ r : ℝ, 0 < r →
    ∃ t, |t| < r ∧ dist (orbit d.v t x) x < r ∧
      ∀ τ, log c ≤ τ → g (orbit d.v t x) ∉ FastLeaf F.toEquiv τ (g x)
  flag : ∀ τ, 0 ≤ τ → τ < log d.l → ∀ x z,
    z ∈ FastLeaf F.toEquiv τ (g x) ↔ ∃ t w, Allowed a b τ w ∧ z = point d i c x t w
  containment : ∀ τ, 0 ≤ τ → τ < log d.l → ∀ x,
    g '' FastLeaf (base d.A).toEquiv τ x ⊆ FastLeaf F.toEquiv τ (g x) ↔ τ < log c
  bijective : ∀ τ, 0 ≤ τ → τ < log d.l → ∀ x,
    BijOn Prod.fst (FastLeaf F.toEquiv τ (g x)) (FastLeaf (base d.A).toEquiv τ x) ↔ log b ≤ τ
  gain : ENNReal.ofReal 2 < lowerHD (haar.map g) ∧
    ∀ S : Set X, 0 < haar S → ENNReal.ofReal 2 < dimH (g '' S)
  box : Tendsto (fun r : ℝ => log (minCoverCard (range g) r) / -log r)
    (𝓝[>] 0) (𝓝 (3 - ratio d c))
  hausdorff : dimH (range g) ≤ ENNReal.ofReal (3 - ratio d c)
  finite : μH[3 - ratio d c] (range g) < ⊤

theorem origin_lower (d : Data) (hc : 1 < c) (n : ℕ) :
    2 * c⁻¹ * c⁻¹ ^ n ≤ value d c (orbit d.v (d.l⁻¹ ^ n) 0) - value d c 0 := by
  have h := ScalarExample.graph_eq_u (c := c) (base_orbit d) (base_zero d.A) (forcing_wave d) 0
  rw [show orbit d.v 0 0 = 0 by simp [orbit]] at h
  unfold value
  erw [ScalarExample.graph_eq_u (base_orbit d) (base_zero d.A) (forcing_wave d),h]
  exact ScalarExample.lower d.expanding hc n

theorem properties (d : Data) (ha : 1 < a) (hab : a < b) (hb : b < d.l) (i : Bool) :
    let c := if i then b else a
    Properties d i a b c (extension d ha (ha.trans hab) i) (lift d i c) := by
  let c := if i then b else a
  have hc : 1 < c := by cases i; exact ha; exact ha.trans hab
  have hl : c < d.l := by cases i; exact hab.trans hb; exact hb
  have hi := invariant_lift d ha (ha.trans hab) i
  refine ⟨smooth_extension d ha (ha.trans hab) i,smooth_extension_symm d ha (ha.trans hab) i,
    fun _ => rfl,continuous_lift d i hc,fun _ => rfl,?_,hi,?_,
    Fourier.haar_graph d (continuous_lift d i hc) (fun _ => rfl) hi,origin_lower d hc,
    power_bounds d i hc hl,Fourier.limit d i hc hl,lift_holder_iff d i hc hl,
    lift_pointwise_holder_iff d i hc hl,fun x _ => close_pair d i hc hl hi x,
    fun _ => fast_leaf_iff d ha (ha.trans hab) i hl,
    fun _ => section_threshold d i hc hl hi,fun _ _ => projection_iff d ha hab hb i,
    Fourier.strict_dimension d i hc hl,lift_box_limit d i hc hl,lift_dimH_le d i hc hl,
    lift_hausdorff_finite d i hc hl⟩
  · exact ⟨_,isCompact_range ((continuous_axis i).comp (continuous_value d hc)),
      fun x => ⟨_,mem_range_self x,rfl⟩⟩
  · exact fun x => skew_rates ha hab (base d.A)
      ((continuous_axis i).comp (Fourier.smooth_forcing d.k).continuous) x _

/-- The matrix can have either determinant sign and need not be symmetric. -/
theorem fourier_examples (A : ToralGL) (k : Mode) (l : ℝ) (v : Vec) (hl : 1 < l)
    (he : Eigen A l v) (hk : frequency k v ≠ 0)
    (ha : 1 < a) (hab : a < b) (hb : b < l) :
    let d := normalize A k l v hl he hk
    Properties d false a b a (extension d ha (ha.trans hab) false) (lift d false a) ∧
    Properties d true a b b (extension d ha (ha.trans hab) true) (lift d true b) ∧
    0 < ratio d a ∧ ratio d a < ratio d b ∧ ratio d b < 1 ∧
    lowerBoxDim (range (lift d true b)) < lowerBoxDim (range (lift d false a)) := by
  let d := normalize A k l v hl he hk
  exact ⟨properties d ha hab hb false,properties d ha hab hb true,
    (ratio_mem d ha (hab.trans hb)).1,
    div_lt_div_of_pos_right (log_lt_log (zero_lt_one.trans ha) hab) (log_pos hl),
    (ratio_mem d (ha.trans hab) hb).2,lift_box_strict d ha hab hb⟩

end
end LedrappierYoung.Fourier
