module

public import PesinBridge.DArcCross
public import PesinBridge.DArcODE

/-!
# Strong-arc witnesses from a typical center-unstable patch

Every common Lipschitz constant fails at some center, even for
arbitrarily small prescribed radii. Under continuity, a single
violation extends to an open set of centers and a common interval
of strong parameters with a positive uniform gap.

The order of the quantifiers matters. This argument alone does not
exclude a pointwise estimate with both constant and radius depending
on the center. Such an estimate would not give the uniform comparison
for Grönwall on the patch.
-/

@[expose] public section

open MeasureTheory Set Metric Filter
open scoped Topology NNReal

namespace InvariantGraphs.CenterArc

variable {V X Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MetricSpace Z]
    {F : V → V} {z : V →L[ℝ] ℝ} {D K H B R : ℝ}
    {proj : V → X} {f : X → X} {e : X → V} {d : X → ℝ}
    {arc : X → ℝ → X} {φ : X → Z} {chart : ℝ × ℝ → X}
    {g : ℝ → ℝ → ℝ} {W : Set (ℝ × ℝ)} {P : Flow g W}

section

variable [MeasurableSpace X]

/-- The same patch works for every positive radius and every finite
nonnegative comparison constant. -/
theorem Flow.Typical.witness (hP : P.Typical chart proj e f d)
    (h : InvariantLine F proj f e d) (hf : Measurable f) (hd : Measurable d)
    (hD : ∀ p, |z (F p) - z p| ≤ D) (hK : 0 ≤ K)
    (hcone : ∀ x, 1 ≤ K * |z (e x)|) (hH : 0 ≤ H)
    (graphs : ∀ t y u : ℝ, (t,y) ∈ W → (t,u) ∈ W →
      Nonempty (Graphs arc φ chart g H t y u))
    (hB : 0 ≤ B) (hR : 0 < R) :
    ∃ p ∈ W, ∃ s : ℝ, |s| < R ∧ B * |s| < dist (φ (chart p)) (φ (arc (chart p) s)) := by
  by_contra! hb
  obtain ⟨L,hL⟩ := vertical_of_bound graphs hH hB hR hb
  exact hP.not_vertical h hf hd hD hK hcone L hL

end

/-- Uniform strict excess on an open rectangle, requiring continuity
only at the single point of violation. -/
theorem open_window [TopologicalSpace X] {G : X × ℝ → ℝ} {x : X} {s : ℝ}
    (hc : ContinuousAt G (x,s)) (hs : |s| < R) (hg : B * |s| < G (x,s)) :
    ∃ Q : Set X, ∃ ρ δ : ℝ, IsOpen Q ∧ x ∈ Q ∧ 0 < ρ ∧ 0 < δ ∧ |s| + ρ < R ∧
      ∀ y ∈ Q, ∀ t : ℝ, |t-s| < ρ → B * |t| + δ ≤ G (y,t) := by
  obtain ⟨δ,hδ,he⟩ := exists_between (sub_pos.mpr hg)
  have hn := (hc.sub (continuousAt_const.mul continuousAt_snd.abs)).eventually
    (lt_mem_nhds he)
  obtain ⟨Q,U,hQ,hx,hU,hsu,hsub⟩ := mem_nhds_prod_iff'.mp hn
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hsu)
  obtain ⟨ρ,hρ,hρ'⟩ := exists_between (lt_min hε (sub_pos.mpr hs))
  obtain ⟨hρε,hρs⟩ := lt_min_iff.mp hρ'
  refine ⟨Q,ρ,δ,hQ,hx,hρ,hδ,by linarith,?_⟩
  intro y hy t ht
  have ht' := hball (show t ∈ ball s ε by rw [mem_ball,Real.dist_eq]; exact ht.trans hρε)
  have h' : δ < G (y,t) - B * |t| := hsub (show (y,t) ∈ Q ×ˢ U from ⟨hy,ht'⟩)
  linarith

variable [MeasurableSpace X] [TopologicalSpace X]

/-- Under full support, the open set of initial points has positive
ambient measure. Its location can depend on the radius and constant. -/
theorem Flow.Typical.open_witness (hP : P.Typical chart proj e f d)
    (h : InvariantLine F proj f e d) (hf : Measurable f) (hd : Measurable d)
    (hD : ∀ p, |z (F p) - z p| ≤ D) (hK : 0 ≤ K)
    (hcone : ∀ x, 1 ≤ K * |z (e x)|) (hH : 0 ≤ H)
    (graphs : ∀ t y u : ℝ, (t,y) ∈ W → (t,u) ∈ W →
      Nonempty (Graphs arc φ chart g H t y u))
    (hc : Continuous (fun q : X × ℝ => dist (φ q.1) (φ (arc q.1 q.2))))
    (μ : Measure X) [μ.IsOpenPosMeasure] (hB : 0 ≤ B) (hR : 0 < R) :
    ∃ Q : Set X, ∃ s ρ δ : ℝ, IsOpen Q ∧ 0 < μ Q ∧ (∃ p ∈ W, chart p ∈ Q) ∧
      0 < ρ ∧ 0 < δ ∧ |s| + ρ < R ∧
      ∀ x ∈ Q, ∀ t : ℝ, |t-s| < ρ → B * |t| + δ ≤ dist (φ x) (φ (arc x t)) := by
  obtain ⟨p,hp,s,hs,hv⟩ := hP.witness h hf hd hD hK hcone hH graphs hB hR
  obtain ⟨Q,ρ,δ,hQ,hq,hρ,hδ,hR',he⟩ :=
    open_window (x := chart p) hc.continuousAt hs hv
  exact ⟨Q,s,ρ,δ,hQ,hQ.measure_pos _ ⟨_,hq⟩,⟨p,hp,hq⟩,hρ,hδ,hR',he⟩

end InvariantGraphs.CenterArc
