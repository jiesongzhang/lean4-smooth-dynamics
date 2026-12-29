import TheoremBBridge.VerticalModel
import TheoremBBridge.SlopeLines

/-!
# Chordal distance is controlled by the graph distance

A smooth local lift to nonzero vectors gives a local Lipschitz bound.
Taking the smaller of the two signed chord lengths avoids any orientation
choice. Compactness supplies the global constant.
-/

open MeasureTheory Manifold Bundle Filter Module Set
open SmoothDynamics.Frame SmoothDynamics.GrowthTransport
open scoped Topology Manifold

namespace LedrappierYoung.Vertical

noncomputable section

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "TX(" d "," N ")" => (fun z : N => TangentSpace I(d) z)

open scoped ContDiff
open InvariantGraphs.CenterProjective InvariantGraphs.ExampleProjective
open RenormalisationCLT.Pesin LedrappierYoung.StrongArc

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

private theorem chord_scalar {u v : W} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    {a b c : ℝ} (hc : 0 < c) (hb : c ≤ ‖b • v‖) :
    chord u v ≤ 2 / c * dist (a • u) (b • v) := by
  rw [norm_smul, hv, mul_one] at hb
  have hn := norm_pos_iff.mp (hc.trans_le hb)
  have he : v - (b⁻¹ * a) • u = b⁻¹ • (b • v - a • u) := by
    rw [smul_sub, inv_smul_smul₀ hn, smul_smul]
  apply (chord_le u v hu hv (b⁻¹ * a)).trans
  rw [he, norm_smul, norm_inv, dist_comm, dist_eq_norm, ← mul_assoc, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (inv_anti₀ hc hb) (by norm_num)) (norm_nonneg _)

private theorem compact_bound {X : Type} [TopologicalSpace X] [CompactSpace X] {u v : X → ℝ}
    (hv : ∀ x, 0 ≤ v x)
    (h : ∀ x, ∃ C : ℝ, ∀ᶠ y in 𝓝 x, u y ≤ C * v y) :
    ∃ B : ℝ, 0 < B ∧ ∀ y, u y ≤ B * v y := by
  choose C hC using h
  let U (x : X) := {y | u y ≤ C x * v y}
  obtain ⟨s, _, hs⟩ := isCompact_univ.elim_nhds_subcover U (fun x _ => hC x)
  obtain ⟨K, hK⟩ := (s.finite_toSet.image C).bddAbove
  refine ⟨max 1 K, zero_lt_one.trans_le (le_max_left _ _), fun y => ?_⟩
  obtain ⟨x, hx, hy⟩ := mem_iUnion₂.mp (hs (mem_univ y))
  exact (show u y ≤ C x * v y from hy).trans (mul_le_mul_of_nonneg_right
    ((hK (mem_image_of_mem _ hx)).trans (le_max_right _ _)) (hv y))

private theorem local_lipschitz {d : ℕ} {N : Type} [MetricSpace N] [ChartedSpace E(d) N]
    [IsManifold I(d) 1 N] [RiemannianBundle TX(d,N)]
    [IsContinuousRiemannianBundle E(d) TX(d,N)] [IsRiemannianManifold I(d) N]
    {z : N} {g : N → W} (hg : ContMDiffAt I(d) 𝓘(ℝ, W) 1 g z) :
    ∃ K : ℝ, ∃ U ∈ 𝓝 z, ∀ x ∈ U, ∀ y ∈ U, dist (g x) (g y) ≤ K * dist x y := by
  obtain ⟨S, hS, hs, A, _, ha⟩ := riemannian_chart (d := d) z
  let e := chartAt E(d) z
  have hc := (contMDiffAt_iff.mp hg).2
  change ContDiffWithinAt ℝ 1 (g ∘ e.symm) (range id) (e z) at hc
  rw [range_id, contDiffWithinAt_univ] at hc
  obtain ⟨K, U, hU, hK⟩ := hc.exists_lipschitzOnWith
  have he : ContinuousAt e z := e.continuousAt (mem_chart_source E(d) z)
  refine ⟨K * A, S ∩ e ⁻¹' U, inter_mem hS (he hU), ?_⟩
  rintro x ⟨hx, hu⟩ y ⟨hy, hv⟩
  have h := hK.dist_le_mul (e x) hu (e y) hv
  simp only [Function.comp_apply, e.left_inv (hs hx), e.left_inv (hs hy)] at h
  exact (h.trans (mul_le_mul_of_nonneg_left (ha _ hx _ hy).1 K.coe_nonneg)).trans_eq
    (mul_assoc _ _ _).symm

namespace ProjectiveModel

variable {M N : Type} [MetricSpace M] [ChartedSpace E(3) M] [IsManifold I(3) ∞ M]
    [RiemannianBundle TX(3,M)] [MetricSpace N] [ChartedSpace E(5) N]
    {proj : N → M} {J : ∀ x : M, TangentSpace I(3) x → N} {r : ℕ∞ω}

private theorem represents (P : ProjectiveModel 5 3 r proj J) (Q : SmoothFrame 3 M W)
    (p : TangentBundle I(3) M) (hp : p.2 ≠ 0) (x : M) (v : W)
    (hv : v ≠ 0) (he : onBundle 3 J p = J x (Q.q x v)) :
    ∃ a : ℝ, (Q.q p.1).symm p.2 = a • v := by
  rcases p with ⟨y,w⟩
  have hn := (Q.q x).map_ne_zero_iff.mpr hv
  have hxy : y = x := (P.over _ _ hp).symm.trans ((congrArg proj he).trans (P.over _ _ hn))
  subst y
  obtain ⟨a, ha⟩ := (P.same_line _ _ _ hp hn).mp he
  refine ⟨a, ?_⟩
  change (Q.q x).symm w = _
  change a • Q.q x v = w at ha
  rw [← ha, map_smul, LinearIsometryEquiv.symm_apply_apply]

variable [IsManifold I(5) 1 N] [RiemannianBundle TX(5,N)]
    [IsContinuousRiemannianBundle E(5) TX(5,N)] [IsRiemannianManifold I(5) N]

private theorem local_chord (P : ProjectiveModel 5 3 r proj J) (Q : SmoothFrame 3 M W)
    (z : N) :
    ∃ B : ℝ, ∃ U ∈ 𝓝 z, ∀ x y : M, ∀ u v : W, ‖u‖ = 1 → ‖v‖ = 1 →
      J x (Q.q x u) ∈ U → J y (Q.q y v) ∈ U →
      chord u v ≤ B * dist (J x (Q.q x u)) (J y (Q.q y v)) := by
  obtain ⟨s, hs, he⟩ := P.sections z
  let g := fun y => (Q.q (s y).1).symm (s y).2
  have hg : ContMDiffAt I(5) 𝓘(ℝ, W) 1 g z :=
    (Q.inverse_smooth _).comp z (hs.of_le P.regularity)
  obtain ⟨K, U, hU, hK⟩ := local_lipschitz hg
  have hn : g z ≠ 0 := (Q.q (s z).1).symm.map_ne_zero_iff.mpr he.self_of_nhds.1
  obtain ⟨c, hc, hc'⟩ := exists_between (norm_pos_iff.mpr hn)
  have hb := hg.continuousAt.norm.eventually (lt_mem_nhds hc')
  refine ⟨2/c * K, {w | w ∈ U ∧ (s w).2 ≠ 0 ∧ onBundle 3 J (s w) = w ∧ c < ‖g w‖},
    ?_, ?_⟩
  · filter_upwards [hU, he, hb] with w hw hw' hw''
    exact ⟨hw, hw'.1, hw'.2, hw''⟩
  rintro x y u v hu hv ⟨hx, hxn, hxe, _⟩ ⟨hy, hyn, hye, hcy⟩
  obtain ⟨a, ha⟩ := P.represents Q _ hxn x u (norm_pos_iff.mp (hu.symm ▸ zero_lt_one)) hxe
  obtain ⟨b, hb'⟩ := P.represents Q _ hyn y v (norm_pos_iff.mp (hv.symm ▸ zero_lt_one)) hye
  have hd := hK _ hx _ hy
  unfold g at hd hcy
  rw [ha, hb'] at hd
  rw [hb'] at hcy
  rw [mul_assoc]
  exact (chord_scalar (a := a) hu hv hc hcy.le).trans
    (mul_le_mul_of_nonneg_left hd (by positivity))

variable [CompactSpace M]

/-- Uniform control for any continuous graph specified by unit columns,
including the case where the chosen signs vary discontinuously. -/
theorem chord_bound (P : ProjectiveModel 5 3 r proj J) (Q : SmoothFrame 3 M W)
    {u : M → W} (hu : ∀ x, ‖u x‖ = 1)
    (hφ : Continuous (fun x => J x (Q.q x (u x)))) :
    ∃ B : ℝ, 0 < B ∧ ∀ x y, chord (u x) (u y) ≤
      B * dist (J x (Q.q x (u x))) (J y (Q.q y (u y))) := by
  let φ := fun x => J x (Q.q x (u x))
  let D := fun p : M × M => dist (φ p.1) (φ p.2)
  have hD : Continuous D := (hφ.comp continuous_fst).dist (hφ.comp continuous_snd)
  suffices h : ∀ p : M × M, ∃ C : ℝ, ∀ᶠ q in 𝓝 p, chord (u q.1) (u q.2) ≤ C * D q by
    obtain ⟨B, hB, hb⟩ := compact_bound (v := D) (u := fun q => chord (u q.1) (u q.2))
      (fun _ => dist_nonneg) h
    exact ⟨B, hB, fun x y => hb (x,y)⟩
  intro p
  by_cases he : φ p.1 = φ p.2
  · obtain ⟨B, U, hU, hb⟩ := P.local_chord Q (φ p.1)
    have hV : U ∈ 𝓝 (φ p.2) := he ▸ hU
    refine ⟨B, ?_⟩
    filter_upwards [((hφ.comp continuous_fst).tendsto p) hU,
      ((hφ.comp continuous_snd).tendsto p) hV] with q hq hq'
    exact hb _ _ _ _ (hu _) (hu _) hq hq'
  obtain ⟨a, ha, ha'⟩ := exists_between (show 0 < D p from dist_pos.mpr he)
  refine ⟨2/a, ?_⟩
  filter_upwards [(hD.tendsto p).eventually (lt_mem_nhds ha')] with q hq
  have hle : ‖u q.2 - u q.1‖ ≤ 2 := by
    simpa [hu, one_add_one_eq_two] using norm_sub_le (u q.2) (u q.1)
  exact (min_le_left _ _).trans (hle.trans (by
    simpa [div_mul_cancel₀ _ ha.ne'] using
      (mul_le_mul_of_nonneg_left (show a ≤ D q from hq.le) (show 0 ≤ 2/a by positivity))))

/-- On the center line of a smooth isometric trivialization the chordal
distance is bounded by a multiple of the graph distance. -/
theorem centerChord_le (P : ProjectiveModel 5 3 r proj J)
    {Q : SmoothFrame 3 M W} {α : ℝ} {f : C1PlusHolderDiffeo I(3) M α}
    {A : M → H ≃L[ℝ] W} {L : Fin 3 → ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}
    (h : LineFrame Q f A L) :
    let φ := ProjectiveBundle.graph (f := f.toHomeomorph.toEquiv) J (h.lines 1)
    ∃ B : ℝ, 0 < B ∧ ∀ x y, centerChord A x y ≤ B * dist (φ x) (φ y) := by
  intro φ
  have he : φ = fun x => J x (Q.q x (A x (axis 1))) := by
    funext x
    exact P.bundle.graph_eq (f := f.toHomeomorph.toEquiv) (h.lines 1) (h.aligned x 1)
      (norm_pos_iff.mp ((h.unit_column x 1).symm ▸ zero_lt_one))
  have hc : Continuous φ := P.bundle.graph_continuous (f := f.toHomeomorph.toEquiv) (h.lines 1)
  rw [he] at hc ⊢
  exact P.chord_bound Q (u := fun x => A x (axis 1)) (fun x => h.unit x 1) hc

end ProjectiveModel
end
end LedrappierYoung.Vertical
