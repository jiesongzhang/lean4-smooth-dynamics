import PesinBridge.Saturation

/-!
# From conditional support on the base to a graph germ

A base conditional gives positive mass to every relatively open piece of
a small disk. If almost all lifted points lie on the distinguished fast
leaf, uniqueness of the lift and closedness of the graph give a whole
neighborhood in its leaf coordinates. The support hypothesis may also be
expressed using backward tubes of the base dynamics alone.
-/

open Filter Topology MeasureTheory Set Bundle Manifold
open scoped ContDiff Manifold
open SmoothDynamics.Pesin RenormalisationCLT.Pesin

namespace InvariantGraphs

/-- Each sufficiently narrow tube is in the support of the measure
restricted to a prescribed wider tube. -/
def TubeSupport {M : Type*} [MetricSpace M] [MeasurableSpace M]
    (f : M ≃ M) (t : ℝ) (x : M) (ρ : Measure M) : Prop :=
  ∀ R : ℝ, 0 < R → ∃ r : ℝ, 0 < r ∧ ∀ y ∈ Tube f t r x,
    ∀ ε : ℝ, 0 < ε → 0 < ρ (Metric.ball y ε ∩ Tube f t R x)

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))

variable {d k : ℕ} {N M : Type}
  [MetricSpace N] [ChartedSpace E(d) N] [MetricSpace M] [ChartedSpace E(k) M]
  [MeasurableSpace M] {α β : ℝ} {proj : N → M} {φ : M → N}
  {P : ImmersedLeaf I(d) N β} {L : ImmersedLeaf I(k) M α} {ρ : Measure M}

/-- The conditional sees every open set meeting a neighborhood of the
center in base leaf coordinates. -/
def DiskSupport (L : ImmersedLeaf I(k) M α) (ρ : Measure M) : Prop :=
  ∀ᶠ v in 𝓝 0, ∀ U : Set E(L.dim), IsOpen U → v ∈ U → 0 < ρ (L.param '' U)

/-- A missing point would project an open patch of the complement
of the graph to a positive-mass subset of the exceptional set. -/
theorem DiskProjection.graph_germ_of_support [CompactSpace M] (h : DiskProjection proj P L)
    (hbij : BijOn proj (range P.param) (range L.param))
    (hid : Function.LeftInverse proj φ) (hc : Continuous φ)
    (hs : DiskSupport L ρ) (hae : ∀ᵐ y ∂ρ, φ y ∈ range P.param) :
    ∀ᶠ u in 𝓝 0, P.param u ∈ range φ := by
  obtain ⟨_, ⟨e, rfl, he, h0, hec, _, _, _⟩, hg⟩ := h.lift
  have lim : Tendsto e (𝓝 0) (𝓝 0) := h0 ▸ hec.continuousAt.tendsto
  let S := e.source ∩ {u | L.param (e u) = proj (P.param u)}
  have hS : S ∈ 𝓝 0 := inter_mem (e.open_source.mem_nhds he) hg
  obtain ⟨s, hsub, hos, hz⟩ := mem_nhds_iff.mp hS
  unfold DiskSupport at hs
  filter_upwards [hos.mem_nhds hz, lim.eventually hs] with u hu hv
  by_contra hn
  let V := s ∩ P.param ⁻¹' (range φ)ᶜ
  have ho : IsOpen V :=
    hos.inter ((isCompact_range hc).isClosed.isOpen_compl.preimage P.holder.1.continuous)
  have hsrc : V ⊆ e.source := fun _ hz => (hsub hz.1).1
  have hpos := hv (e '' V) (e.isOpen_image_of_subset_source ho hsrc) ⟨u, ⟨hu, hn⟩, rfl⟩
  apply hpos.ne'
  refine measure_mono_null ?_ (ae_iff.mp hae)
  rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
  intro hw'
  have hew : L.param (e w) = proj (P.param w) := (hsub hw.1).2
  have hh : φ (L.param (e w)) = P.param w :=
    hbij.injOn hw' (mem_range_self w) ((hid _).trans hew)
  exact hw.2 ⟨_, hh⟩

variable [IsManifold I(k) ∞ M] [RiemannianBundle (fun x : M => TangentSpace I(k) x)]
  {x : M} {f : M ≃ M} {t : ℝ}

/-- The inverse leaf coordinate is continuous near the center and
recovers every point of a sufficiently small tube. -/
theorem FastDisk.diskSupport_of_tubeSupport (hL : FastDisk I(k) f t x L)
    (hs : TubeSupport f t x ρ) : DiskSupport L ρ := by
  obtain ⟨e, hctrl, he⟩ := hL.control
  have hc : L.param 0 = x := hL.center
  subst x
  obtain ⟨D, _, hD, _, hinv⟩ := hctrl.inverse
  obtain ⟨R, hR, hRD⟩ := exists_between hD
  have hleft (y : M) (hy : y ∈ Tube f t R (L.param 0)) : L.param (e y) = y :=
    (hinv y (fun i => (hy i).trans_lt (mul_lt_mul_of_pos_right hRD (Real.exp_pos _)))).1
  obtain ⟨r, hr, hmass⟩ := hs R hR
  have he' : ContMDiffAt I(k) I(L.dim) 1 e (L.param 0) := he.of_le (by simp)
  have hce : ∀ᶠ v in 𝓝 0, ContinuousAt e (L.param v) :=
    L.holder.1.continuous.continuousAt.eventually
      (((contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp he').mono fun _ hz => hz.continuousAt)
  unfold DiskSupport
  filter_upwards [tube_preimage_mem_of_leafControl hctrl hR,
    tube_preimage_mem_of_leafControl hctrl hr, hce] with v hv hv' hcv
  intro U hopen hU
  have heq : e (L.param v) = v := L.injective (hleft _ hv)
  have hopen' : e ⁻¹' U ∈ 𝓝 (L.param v) := hcv (hopen.mem_nhds (heq.symm ▸ hU))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hopen'
  refine lt_of_lt_of_le (hmass _ hv' ε hε) (measure_mono ?_)
  intro y hy
  exact ⟨e y, hball hy.1, hleft y hy.2⟩

/-- On a fast disk the two formulations of full local support agree. -/
theorem FastDisk.tubeSupport_iff_diskSupport (hL : FastDisk I(k) f t x L) :
    TubeSupport f t x ρ ↔ DiskSupport L ρ := by
  refine ⟨hL.diskSupport_of_tubeSupport, ?_⟩
  intro hs R hR
  obtain ⟨_, hctrl, _⟩ := hL.control
  have hc : L.param 0 = x := hL.center
  subst x
  obtain ⟨s, hsub, hos, hz⟩ :=
    mem_nhds_iff.mp (tube_preimage_mem_of_leafControl hctrl hR)
  unfold DiskSupport at hs
  obtain ⟨r₀, hr₀, hcover⟩ :=
    tube_subset_image_of_leafControl hctrl (inter_mem (hos.mem_nhds hz) hs)
  obtain ⟨r, hr, hsmall⟩ := exists_between hr₀
  refine ⟨r, hr, ?_⟩
  intro y hy ε hε
  obtain ⟨v, ⟨hv, hv'⟩, rfl⟩ := hcover r hr hsmall hy
  have hpos := hv' _ (hos.inter (Metric.isOpen_ball.preimage L.holder.1.continuous))
    ⟨hv, Metric.mem_ball_self hε⟩
  refine lt_of_lt_of_le hpos (measure_mono ?_)
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨hw.2, hsub hw.1⟩

variable [IsManifold I(d) ∞ N] [RiemannianBundle (fun y : N => TangentSpace I(d) y)]
  {F : N ≃ N}

/-- The support input is entirely on the base. The lifted conditional
is only required to belong to the correct fast leaf almost surely. -/
theorem DiskProjection.graph_germ_of_tube_support [CompactSpace M]
    (h : DiskProjection proj P L)
    (hP : FastDisk I(d) F t (φ x) P) (hL : FastDisk I(k) f t x L)
    (hbij : BijOn proj (range P.param) (range L.param))
    (hid : Function.LeftInverse proj φ) (hc : Continuous φ)
    (hs : TubeSupport f t x ρ) (hae : ∀ᵐ y ∂ρ, φ y ∈ FastLeaf F t (φ x)) :
    ∀ᶠ u in 𝓝 0, P.param u ∈ range φ := by
  rw [hP.leaf] at hae
  exact h.graph_germ_of_support hbij hid hc (hL.diskSupport_of_tubeSupport hs) hae

end InvariantGraphs
