import TheoremBBridge.VerticalSupported

/-!
# From one bounded backward tube to intrinsic continuity

If a continuous local disk lies in a fixed tube at a strictly stronger
rate, its points converge to the center in the intrinsic topology of
the fast leaf. No individual path data or distortion constants are used.
-/

open MeasureTheory Manifold Bundle Filter Module Set
open SmoothDynamics.Frame SmoothDynamics.GrowthTransport
open scoped Topology Manifold

namespace LedrappierYoung.Vertical

noncomputable section

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "TX(" d "," N ")" => (fun z : N => TangentSpace I(d) z)


open scoped ContDiff MeasureTheory ENNReal NNReal
open RenormalisationCLT.Pesin InvariantGraphs SmoothDynamics.Pesin
open SmoothDynamics.ConditionalPlaques SmoothDynamics.ConditionalTower
open LedrappierYoung.StrongArc


theorem tube_germ {X Y : Type} [MetricSpace X] [TopologicalSpace Y]
    {f : X ≃ X} {chart : Y → X} {p : Y} {x : X}
    {b t r R : ℝ} (hi : Continuous f.symm) (hc : Tendsto chart (𝓝 p) (𝓝 x))
    (hb : t < b) (hr : 0 < r) (h : ∀ᶠ q in 𝓝 p, chart q ∈ Tube f b R x) :
    ∀ᶠ q in 𝓝 p, chart q ∈ Tube f t r x := by
  have he := Real.tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hb))
  obtain ⟨k,hk⟩ := eventually_atTop.mp (he.eventually (eventually_ge_atTop (R / r)))
  have hsmall : ∀ᶠ q in 𝓝 p, ∀ n ∈ Iio k,
      dist (f.symm^[n] x) (f.symm^[n] (chart q)) ≤ r * Real.exp (-t*n) := by
    apply (eventually_all_finite (finite_Iio k)).mpr
    intro n _
    exact (tendsto_const_nhds.dist (((hi.iterate n).tendsto x).comp hc)).eventually_le_const
      (by rw [dist_self]; positivity)
  filter_upwards [h,hsmall] with q hq hs n
  rcases lt_or_ge n k with hn | hn
  · exact hs n hn
  have hle := (div_le_iff₀ hr).mp (hk n hn)
  apply (hq n).trans
  apply (mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le).trans_eq
  simp only [Function.comp_apply]
  rw [mul_comm _ r, mul_assoc, ← Real.exp_add]
  ring_nf

variable {M : Type} [MetricSpace M] [ChartedSpace E(3) M] [IsManifold I(3) ∞ M]
    [RiemannianBundle TX(3,M)] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    [IsContMDiffRiemannianBundle I(3) ∞ E(3) TX(3,M)]
    [ConnectedSpace M] [IsRiemannianManifold I(3) M]
    {μ : Measure M} [IsProbabilityMeasure μ] {α a c t : ℝ}

theorem ae_tube_in_leafBall (f : C1PlusHolderDiffeo I(3) M α) (he : Ergodic f μ)
    (ht : 0 < t) (htc : t < c)
    (hcut : ∀ᵐ x ∂μ, IsLeast (exponentsAt I(3) f x ∩ Ici t) c) :
    ∀ᵐ x ∂μ, ∀ r > (0 : ℝ), ∃ R > (0 : ℝ),
      Tube f.toHomeomorph.toEquiv t R x ⊆ leafBall f.toHomeomorph.toEquiv t r x := by
  filter_upwards [ae_leafBall_topology f μ he ht htc hcut] with x hx r hr
  obtain ⟨L,hL,hP,_,hsub,hw⟩ := hx
  have he : L.param 0 = x := hL.center
  let S := leafBall f.toHomeomorph.toEquiv t r (L.param 0)
  have hu : L.param ⁻¹' S ∈ 𝓝 0 := by
    refine (hw 0 _).mpr ⟨r,hr,fun y hy => ?_⟩
    have hm := hsub r 0 hy
    rw [hL.leaf] at hm
    obtain ⟨w,rfl⟩ := hm
    exact ⟨w,hy,rfl⟩
  obtain ⟨R,hR,hR'⟩ := (hP 0).1 _ hu
  rw [← he]
  exact ⟨R,hR,hR'.trans (image_preimage_subset _ _)⟩

end
end LedrappierYoung.Vertical
