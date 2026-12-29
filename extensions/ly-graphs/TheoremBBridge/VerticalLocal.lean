import TheoremBBridge.VerticalFlow
import TheoremBBridge.VerticalSupported

/-!
# Shrinking a single projected center-unstable disk

It suffices to have a geometrically regular chart once at each selected
center. All smaller patches use the same curves. In particular, neither
solutions of the center ODE nor the pairwise graph intersection data
are extra inputs.
-/

open Filter MeasureTheory Set InvariantGraphs InvariantGraphs.CenterArc
open LedrappierYoung.StrongArc TopologicalSpace
open scoped Topology ContDiff NNReal

namespace LedrappierYoung.Vertical

noncomputable section

variable {X V : Type} [MetricSpace X] [MeasurableSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : X ≃ X} {v : X → ℝ} {arc : X → ℝ → X} {P : CenterLift f v V}
    {u : V →L[ℝ] ℝ} {chart : ℝ × ℝ → X} {base : V} {ρ H t y : ℝ}

namespace PlanarDisk

variable (B : PlanarDisk P arc)

def localPatch {r : ℝ} (hr : 0 < r) (hR : 5*r ≤ B.ρ)
    (hm : Measurable B.chart)
    (hmetric : ∃ L : ℝ≥0, ∀ p ∈ square r, ∀ q ∈ square r,
      dist p q ≤ L * dist (B.chart p) (B.chart q))
    {G : Set X} (hG : ∀ p ∈ square r, B.chart p ∈ G) :
    LocalPatch f arc P.observation v G V where
  F := P.F
  proj := P.proj
  e := P.e
  d := P.d
  inv := P.inv
  meas := P.meas
  expansion := P.expansion
  z := P.z
  D := P.D
  displacement := P.displacement
  K := P.K
  nonneg := P.nonneg
  cone := P.cone
  g := B.field
  W := square r
  chart := B.chart
  measurable := hm
  metric := hmetric
  contained := hG
  P := B.flow hr (by linarith)
  arcs := B.lifted hr (by linarith)
  H := B.bound
  hH := B.bound_nonneg
  graphs := fun _ _ _ => B.graphs hR

/-- Local inverse metric control and continuity for the intrinsic topology. -/
structure Regular (t : ℝ) (x : X) : Prop where
  measurable : Measurable B.chart
  inverse : ∃ L : ℝ≥0, ∃ S ∈ 𝓝 (0 : ℝ × ℝ), ∀ p ∈ S, ∀ q ∈ S,
    dist p q ≤ L * dist (B.chart p) (B.chart q)
  intrinsic : ∀ r > (0 : ℝ), ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), B.chart p ∈ leafBall f t r x

omit [MetricSpace X] in
private theorem square_nhds {S : Set (ℝ × ℝ)} (hS : S ∈ 𝓝 0) :
    ∃ r > (0:ℝ), 5*r ≤ B.ρ ∧ square r ⊆ S := by
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp hS
  obtain ⟨r,hr,hle⟩ := exists_between (lt_min hδ (show 0 < B.ρ/5 from by
    exact div_pos B.pos (by norm_num)))
  obtain ⟨hd,hρ⟩ := lt_min_iff.mp hle
  refine ⟨r, hr, by linarith, ?_⟩
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  apply hsub
  rw [Metric.mem_ball, Prod.dist_eq]
  change max (dist x 0) (dist y 0) < δ
  rw [Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
  exact (max_le (abs_le.mpr hx) (abs_le.mpr hy)).trans_lt hd

theorem patches {x : X} (h : B.Regular t x) (r : ℝ) (hr : 0 < r) :
    Nonempty (LocalPatch f arc P.observation v (leafBall f t r x) V) := by
  obtain ⟨L,S,hS,hm⟩ := h.inverse
  obtain ⟨d,hd,hρ,hsub⟩ := B.square_nhds (inter_mem hS (h.intrinsic r hr))
  exact ⟨B.localPatch hd hρ h.measurable
    ⟨L, fun p hp q hq => hm p (hsub hp).1 q (hsub hq).1⟩ (fun _ hp => (hsub hp).2)⟩

end PlanarDisk

theorem CenterLift.local_patches {μ : Measure X} {c : ℝ} (P : CenterLift f v V)
    (ht : 0 < t) (htc : t < c)
    (h : ∃ᶠ x in ae μ, ∃ B : PlanarDisk P arc, B.Regular t x) :
    HasLocalPatches μ f arc P.observation v c V := by
  refine ⟨t,ht,htc,h.mono ?_⟩
  rintro x ⟨B,hB⟩
  exact Eventually.frequently ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).mono
    fun r hr => B.patches hB r hr)

end
end LedrappierYoung.Vertical
