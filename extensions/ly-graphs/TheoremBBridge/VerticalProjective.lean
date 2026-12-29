import TheoremBBridge.VerticalKernel

/-!
# A geometric model of the projectivized tangent bundle

The total space is an ordinary manifold. Points over x are the rays of
its base tangent space. The charts supply only local differentiable
representatives, and no growth or distortion estimates. The one-step
action is the projectivization of the actual manifold derivative.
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

variable {d k : ℕ} {N M : Type} [MetricSpace M] [ChartedSpace E(k) M]
    [IsManifold I(k) ∞ M] [RiemannianBundle TX(k,M)]
    [MetricSpace N] [ChartedSpace E(d) N]
    {J : ∀ x : M, TangentSpace I(k) x → N} {proj : N → M}

/-- A smooth model of the bundle of lines, using a map on nonzero tangent
vectors. Its values on the zero section are immaterial. -/
structure ProjectiveBundle (d k : ℕ) {N M : Type} [MetricSpace M] [ChartedSpace E(k) M]
    [IsManifold I(k) ∞ M] [RiemannianBundle TX(k,M)]
    [MetricSpace N] [ChartedSpace E(d) N]
    (proj : N → M) (J : ∀ x : M, TangentSpace I(k) x → N) : Prop where
  smooth : SmoothRays d k J
  over : ∀ x v, v ≠ 0 → proj (J x v) = x
  scale : ∀ x v, v ≠ 0 → ∀ t : ℝ, t ≠ 0 → J x (t • v) = J x v
  cover : ∀ z, ∃ v : TangentSpace I(k) (proj z), v ≠ 0 ∧ J (proj z) v = z
  local_lift : ∀ x v, v ≠ 0 → ∃ s : N → TangentSpace I(k) x,
    MDifferentiableAt I(d) 𝓘(ℝ, TangentSpace I(k) x) s (J x v) ∧ s (J x v) ≠ 0 ∧
    ∀ᶠ y in 𝓝 (J x v), ∀ w, w ≠ 0 → J x w = y → s y ∈ Submodule.span ℝ {w}

namespace ProjectiveBundle

theorem toRayProjection (P : ProjectiveBundle d k proj J) : RayProjection d k proj J := by
  refine ⟨P.smooth.diff, fun x v hv t ht => P.scale x v hv t ht.ne', P.over, ?_⟩
  intro x v hv w hw
  obtain ⟨s, hs, hn, hl⟩ := P.local_lift x v hv
  have hd := P.smooth.diff x v hv
  apply kernel_of_representative hd hs hn _ hw
  filter_upwards [hd.continuousAt.eventually hl, eventually_ne_nhds hv] with u hu hu'
  exact hu u hu' rfl

/-- A local lift also excludes any extra identifications of distinct lines. -/
theorem same_line (P : ProjectiveBundle d k proj J) {x : M} {v w : TangentSpace I(k) x}
    (hv : v ≠ 0) (hw : w ≠ 0) : J x v = J x w ↔ ∃ r : ℝ, r • w = v := by
  constructor
  · intro he
    obtain ⟨s, _, hn, hl⟩ := P.local_lift x v hv
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (hl.self_of_nhds _ hv rfl)
    obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.mp (hl.self_of_nhds _ hw he.symm)
    have ht' : t ≠ 0 := fun h => hn (by rw [← ht, h, zero_smul])
    exact ⟨t⁻¹ * u, by rw [← smul_smul, hu, ← ht, inv_smul_smul₀ ht']⟩
  · rintro ⟨r, rfl⟩
    exact P.scale _ _ hw r (fun h => hv (by rw [h, zero_smul]))

/-- The point in the ambient manifold corresponding to a line. -/
def point (k : ℕ) {N M : Type} [MetricSpace M] [ChartedSpace E(k) M]
    (J : ∀ x : M, TangentSpace I(k) x → N)
    (x : M) (l : Projectivization ℝ (TangentSpace I(k) x)) : N := J x l.rep

theorem point_mk (P : ProjectiveBundle d k proj J) (x : M)
    (v : TangentSpace I(k) x) (hv : v ≠ 0) :
    point k J x (Projectivization.mk ℝ v hv) = J x v :=
  (P.same_line (Projectivization.rep_ne_zero _) hv).mpr
    ((Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mp (Projectivization.mk_rep _))

theorem point_injective (P : ProjectiveBundle d k proj J) (x : M) :
    Function.Injective (point k J x) := by
  intro l r h
  have ht := (P.same_line l.rep_ne_zero r.rep_ne_zero).mp h
  exact l.mk_rep.symm.trans (((Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr ht).trans r.mk_rep)

theorem rayAction (P : ProjectiveBundle d k proj J) {f : M ≃ M} {F : N ≃ N}
    (hf : ContMDiff I(k) I(k) 1 f) (hi : ContMDiff I(k) I(k) 1 f.symm)
    (h : ∀ x l, F (point k J x l) =
      point k J (f x) (Projectivization.map (mfderiv I(k) I(k) f x).toLinearMap
        (tangent_injective hf hi x) l)) : RayAction k F f J := by
  intro x v hv
  have he := h x (Projectivization.mk ℝ v hv)
  rw [P.point_mk, Projectivization.map_mk, P.point_mk] at he
  exact he

theorem semiconj (P : ProjectiveBundle d k proj J) {f : M ≃ M} {F : N ≃ N}
    (hf : ContMDiff I(k) I(k) 1 f) (hi : ContMDiff I(k) I(k) 1 f.symm)
    (h : RayAction k F f J) : Function.Semiconj proj F f := by
  intro z
  obtain ⟨v, hv, he⟩ := P.cover z
  have hs := h _ _ hv
  rw [he] at hs
  rw [hs]
  exact P.over _ _ ((map_ne_zero_iff _ (tangent_injective hf hi _)).mpr hv)

omit [IsManifold I(k) ∞ M] [RiemannianBundle TX(k,M)] in
private theorem surjective_of_section {s : M → N} {x : M}
    (hp : MDifferentiableAt I(d) I(k) proj (s x))
    (hs : MDifferentiableAt I(k) I(d) s x) (h : proj ∘ s =ᶠ[𝓝 x] id) :
    Function.Surjective (mfderiv I(d) I(k) proj (s x)) := by
  have hsur : Function.Surjective (mfderiv I(k) I(k) (proj ∘ s) x) := by
    rw [h.mfderiv_eq, mfderiv_id]
    exact (tangentSpaceCast I(k) _ _).surjective
  rw [mfderiv_comp x hp hs] at hsur
  intro w
  obtain ⟨v, hv⟩ := hsur w
  exact ⟨mfderiv I(k) I(d) s x v, hv⟩

/-- Local sections through any given ray imply that the derivative of
the projection is onto. -/
theorem surjective (P : ProjectiveBundle d k proj J)
    (hp : ContMDiff I(d) I(k) 1 proj) (z : N) :
    Function.Surjective (mfderiv I(d) I(k) proj z) := by
  obtain ⟨v, hv, hz⟩ := P.cover z
  let x := proj z
  let t := trivializationAt E(k) TX(k,M) x
  have hx : x ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  let e := t.continuousLinearEquivAt ℝ x hx
  let u := e v
  have hu : u ≠ 0 := (map_ne_zero_iff _ e.injective).mpr hv
  let s := fun y : M => chartFamily x J (y, u)
  have hs : MDifferentiableAt I(k) I(d) s x :=
    (((P.smooth.chart x hx hu).comp x (contMDiffAt_id.prodMk contMDiffAt_const))).mdifferentiableAt
      one_ne_zero
  have hsec : proj ∘ s =ᶠ[𝓝 x] id := by
    filter_upwards [t.open_baseSet.mem_nhds hx] with y hy
    apply P.over
    change t.symmL ℝ y u ≠ 0
    rw [← t.symm_continuousLinearEquivAt_eq' hy]
    exact (map_ne_zero_iff _ (t.continuousLinearEquivAt ℝ y hy).symm.injective).mpr hu
  have h0 : s x = z := by
    change J x (t.symmL ℝ x u) = z
    rw [← t.symm_continuousLinearEquivAt_eq' hx]
    change J x (e.symm (e v)) = z
    rw [e.symm_apply_apply]
    exact hz
  exact h0 ▸ surjective_of_section (hp.mdifferentiable one_ne_zero _) hs hsec

end ProjectiveBundle
end
end LedrappierYoung.Vertical
