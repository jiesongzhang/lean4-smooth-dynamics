import PesinBridge.DArcWitness
import PesinBridge.DBox
import PesinBridge.CLength

/-!
# From a typical center patch to return estimates

The constant in the forward slope estimate can be nonuniform in space.
It is bounded on a measurable set G. Only the support of the measure
restricted to G needs to contain the chosen patch. No open condition on
the regularity function is imposed.
-/

open Filter Topology Set MeasureTheory

namespace InvariantGraphs.CenterArc

variable {X Z : Type} [MetricSpace X] [MeasurableSpace X] [MetricSpace Z]
  {μ : Measure X} {f : X ≃ X} {arc : X → ℝ → X} {φ : X → Z} {B R : ℝ}
  {G : Set X}

/-- Geometric inputs on one local center-unstable surface. -/
structure Patch (μ : Measure X) (f : X ≃ X) (arc : X → ℝ → X) (φ : X → Z)
    (G : Set X) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  F : V → V
  proj : V → X
  e : X → V
  d : X → ℝ
  inv : InvariantLine F proj f e d
  meas : Measurable d
  z : V →L[ℝ] ℝ
  D : ℝ
  displacement : ∀ q, |z (F q) - z q| ≤ D
  K : ℝ
  nonneg : 0 ≤ K
  cone : ∀ x, 1 ≤ K * |z (e x)|
  g : ℝ → ℝ → ℝ
  W : Set (ℝ × ℝ)
  chart : ℝ × ℝ → X
  P : Flow g W
  typical : P.Typical chart proj e f d
  H : ℝ
  hH : 0 ≤ H
  graphs : ∀ t y u : ℝ, (t,y) ∈ W → (t,u) ∈ W →
    Nonempty (Graphs arc φ chart g H t y u)
  support : ∀ p ∈ W, chart p ∈ (μ.restrict G).support

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem Patch.block [BorelSpace X] (P : Patch μ f arc φ G V)
    (hf : Measurable f) (hm : MeasurableSet G)
    (hc : Continuous (fun q : X × ℝ => dist (φ q.1) (φ (arc q.1 q.2))))
    (hB : 0 ≤ B) (hR : 0 < R) :
    ∃ Q ⊆ G, MeasurableSet Q ∧ 0 < μ Q ∧ ∃ s δ : ℝ, |s| < R ∧ 0 < δ ∧
      ∀ x ∈ Q, B * |s| + δ ≤ dist (φ x) (φ (arc x s)) := by
  obtain ⟨p,hp,s,hs,hv⟩ := P.typical.witness P.inv hf P.meas P.displacement P.nonneg
    P.cone P.hH P.graphs hB hR
  obtain ⟨U,ρ,δ,hU,hx,hρ,hδ,_,he⟩ :=
    open_window (x := P.chart p) hc.continuousAt hs hv
  have hpos := (Measure.mem_support_iff_forall (P.chart p)).mp (P.support p hp) U
    (hU.mem_nhds hx)
  rw [Measure.restrict_apply hU.measurableSet] at hpos
  exact ⟨U ∩ G,inter_subset_right,hU.measurableSet.inter hm,hpos,s,δ,hs,hδ,
    fun x hx => he x hx.1 s (by simpa using hρ)⟩

end InvariantGraphs.CenterArc

namespace InvariantGraphs.DOscillation

variable {X Z : Type} [MetricSpace X] [MetricSpace Z]
    {f : X ≃ X} {arc : X → ℝ → X} {φ : X → Z} {t R B : ℝ}
    {G : Set X} {x : X} {U V : ℕ → ℝ}

noncomputable def arcOsc (f : X ≃ X) (t : ℝ) (φ : X → Z) :=
  angleOsc (fun x r => leafBall f t r x) (fun x y => dist (φ x) (φ y))

/-- Distortion on strong arcs and the two endpoint slope comparisons.
The first comparison is needed only on returns to G. -/
structure ArcEstimates (f : X ≃ X) (t : ℝ) (φ : X → Z) (arc : X → ℝ → X)
    (G : Set X) (B R : ℝ) (x : X) (U V : ℕ → ℝ) : Prop where
  forward : ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ᶠ n : ℕ in atTop, f^[n] x ∈ G →
    ∀ s : ℝ, |s| < R →
      let y := f.symm^[n] (arc (f^[n] x) s)
      y ∈ leafBall f t (C / U n) x ∧
      dist (φ (f^[n] x)) (φ (arc (f^[n] x) s)) ≤
        K * (U n / V n) * dist (φ x) (φ y) + B * |s|
  backward : ∃ K η : ℝ, 0 < K ∧ 0 < η ∧ ∀ᶠ n : ℕ in atTop, f^[n] x ∈ G →
    ∀ r : ℝ, 0 < r → r * U n ≤ η → ∀ y ∈ leafBall f t r x,
      dist (φ x) (φ y) ≤ K * (r + 1 / (U n / V n) + r * ∑ i ∈ Finset.range n, V i)

theorem ArcEstimates.estimates [CompactSpace X] (h : ArcEstimates f t φ arc G B R x U V)
    (hm : Continuous φ) (hu : ∀ n, 0 < U n) (hv : ∀ n, 0 < V n)
    {Q : Set X} (hQ : Q ⊆ G) {s δ : ℝ} (hs : |s| < R) (hδ : 0 < δ)
    (hw : ∀ z ∈ Q, B * |s| + δ ≤ dist (φ z) (φ (arc z s))) :
    Estimates (fun n => f^[n] x ∈ Q) U V (arcOsc f t φ x) := by
  obtain ⟨C,K,hC,hK,hlo⟩ := h.forward
  obtain ⟨L,η,hL,hη,hhi⟩ := h.backward
  refine ⟨C,δ/K,L,η,hC,div_pos hδ hK,hL,hη,?_,?_⟩
  · filter_upwards [hlo] with n hn hn' r hr
    obtain ⟨hy,he⟩ := hn (hQ hn') s hs
    let y := f.symm^[n] (arc (f^[n] x) s)
    have hh : δ ≤ K * (U n / V n) * dist (φ x) (φ y) := by
      have hh' := (hw _ hn').trans he
      rw [add_comm] at hh'
      exact le_of_add_le_add_right hh'
    have hd : δ / K / (U n / V n) ≤ dist (φ x) (φ y) := by
      rw [div_le_iff₀ (div_pos (hu n) (hv n)),div_le_iff₀ hK]
      exact hh.trans_eq (by ring)
    have hb : BddAbove (Set.range fun z => dist (φ x) (φ z)) :=
      (isCompact_range (continuous_const.dist hm)).bddAbove
    exact hd.trans (le_csSup (hb.mono (image_subset_range _ _))
      (mem_image_of_mem _ (leafBall_mono hr.le hy)))
  · filter_upwards [hhi] with n hn hn' r hr hsmall
    exact csSup_le (Set.Nonempty.image _ ⟨x,mem_leafBall_self hr⟩)
      (forall_mem_image.mpr (hn (hQ hn') r hr hsmall))

end InvariantGraphs.DOscillation
