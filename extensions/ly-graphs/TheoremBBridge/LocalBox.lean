import TheoremBBridge.LocalBoxPacking
import TheoremDProduct
import TheoremBBridge.CUTorusVolume
import TheoremBBridge.CUFinalPower

/-!
# The lower box bound in each open region of positive mass

The projection from the projective bundle is Lipschitz and controls the
location of the graph balls used in a cover. The chord distance in the
base frame is controlled by the ambient graph distance. A single cutoff
inside the exponent gap therefore supplies the excursions needed by the
local packing theorem. The same proof works with either time direction.
-/

open MeasureTheory Manifold Bundle Filter Module Set
open scoped Topology Manifold ContDiff MeasureTheory ENNReal NNReal
open RenormalisationCLT.Pesin InvariantGraphs InvariantGraphs.DOscillation
open InvariantGraphs.LedrappierYoung SmoothDynamics.GraphPacking
open InvariantGraphs.CenterProjective InvariantGraphs.ExampleProjective
open LedrappierYoung.StrongArc LedrappierYoung.StrongArc.Cone
open LedrappierYoung.RealPlane

namespace LedrappierYoung.Vertical
noncomputable section

/-- An open-region estimate in the base also holds on every open
part of the graph with positive mass for the lifted measure. -/
theorem local_box_inter {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} {g : X → Y} {q : ℝ≥0∞} (hg : Continuous g)
    (hbox : ∀ U : Set X, IsOpen U → 0 < μ U → q ≤ lowerBoxDim (g '' U))
    (V : Set Y) (hV : IsOpen V) (hpos : 0 < μ.map g V) :
    q ≤ lowerBoxDim (range g ∩ V) := by
  rw [Measure.map_apply hg.measurable hV.measurableSet] at hpos
  rw [inter_comm,← image_preimage_eq_inter_range]
  exact hbox _ (hV.preimage hg) hpos

/-- A comparison with the observation on an intrinsic ball suffices
for local box dimension. The comparison may lose a constant. -/
theorem local_box_of_leaf_powers {X Y Z : Type}
    [MetricSpace X] [MetricSpace Y] [MetricSpace Z] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] {μ : Measure X} [IsFiniteMeasure μ]
    {g : X → Y} {p : Y → X} {T : X ≃ X} {φ : X → Z}
    {K : ℝ≥0} {d κ B t : ℝ} {U : Set X}
    (hg : Continuous g) (hp : LipschitzWith K p) (hs : Function.LeftInverse p g)
    (hvol : μ ≪ (μH[d] : Measure X)) (hU : IsOpen U) (hpos : 0 < μ U)
    (hκ : κ < 1) (hB : 0 < B)
    (hcmp : ∀ x y, dist (φ x) (φ y) ≤ B * dist (g x) (g y))
    (hpow : ∀ᵐ x ∂μ.restrict U, SharpLeafExponent T φ x {t} κ) :
    ENNReal.ofReal (d + 1 - κ) ≤ lowerBoxDim (g '' U) := by
  refine local_lowerBoxDim_graph hg hp hs hvol hU hpos hκ ?_
  intro θ hθ _
  filter_upwards [hpow] with x hx
  filter_upwards [hx.2 θ hθ B,self_mem_nhdsWithin] with r he hr
  obtain ⟨y,hy,hxy⟩ := he t (mem_singleton _)
  obtain ⟨hC,hx',hsub⟩ := intrinsic_ball_properties T t x (show 0 < r from hr)
  refine ⟨_,hC,hx',hsub,y,hy,?_⟩
  rw [dist_comm]
  exact (lt_of_mul_lt_mul_left (hxy.trans_le (hcmp x y)) hB.le).le

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))

open FlatTorus ProjectiveModel ProjectiveBundle

set_option maxHeartbeats 2200000 in
/-- Local form of the lower box assertion of Theorem D. Here `T` is
the base dynamics in the expanding time direction for the center. -/
theorem local_box_of_angle (f : Space ≃ₘ^2⟮I(3), I(3)⟯ Space)
    {L : Fin 3 → ∀ x : Space, Submodule ℝ (TangentSpace I(3) x)}
    (hL : ∀ i, InvariantTangentLine 3 f (L i))
    (hE : ∃ E, Nonempty (LineFrame FlatTorus.frame (C1PlusHolderDiffeo.ofContMDiffTwo f) E L))
    {μ : Measure Space} [IsProbabilityMeasure μ] (hv : μ ≪ FlatTorus.lebesgue)
    {c a : ℝ} (hc : 0 < c) (ha : 2*c < a) {T : Space ≃ Space}
    (hang : ∀ᵐ x ∂μ, TendstoLocallyUniformlyOn
      (fun r t => Real.log (arcAngleOsc T t
        (FlatTorus.frame.observation (f := C1PlusHolderDiffeo.ofContMDiffTwo f)
          (hL 1)) x r) / Real.log r)
      (fun _ => 1 - c/a) (𝓝[>] 0) (Ioo c a))
    (U : Set Space) (hU : IsOpen U) (hpos : 0 < μ U) :
    ENNReal.ofReal (3 + c/a) ≤
      lowerBoxDim (graph (f := f.toEquiv) RealPlane.direction (hL 1) '' U) := by
  obtain ⟨E,⟨R⟩⟩ := hE
  obtain ⟨B,hB,hcomp⟩ := torus_projective.centerChord_le R
  obtain ⟨_,hp⟩ := RenormalisationCLT.Manifold.exists_lipschitzWith_of_contMDiff
    (RealPlane.base (M := Space)) torus_projective.one.projection
  obtain ⟨t,hct,hta⟩ := exists_between (show c < a by linarith)
  obtain ⟨_,hk,hs⟩ := power_of_angular_limit hc ha
    (observed_le_two (f := C1PlusHolderDiffeo.ofContMDiffTwo f) FlatTorus.frame (hL 1)) hang
  let φ := FlatTorus.frame.observation (f := C1PlusHolderDiffeo.ofContMDiffTwo f) (hL 1)
  have heq : LedrappierYoung.StrongArc.direction E = φ := R.direction_eq
  rw [show (3 : ℝ) + c/a = 3 + 1 - (1 - c/a) by ring]
  refine local_box_of_leaf_powers (φ := φ) (t := t) (T := T)
    (torus_projective.bundle.graph_continuous (f := f.toEquiv) (hL 1)) hp
    (torus_projective.bundle.graph_leftInverse (f := f.toEquiv) (hL 1))
    ((FlatTorus.ac_iff μ).mpr hv) hU hpos hk hB ?_ ?_
  · intro x y
    rw [← heq,dist_direction]
    exact hcomp x y
  exact ae_restrict_of_ae (hs.mono fun _ hx =>
    hx.1 {t} (singleton_subset_iff.mpr ⟨hct,hta⟩) isCompact_singleton)

end
end LedrappierYoung.Vertical
