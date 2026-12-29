import TheoremBBridge.VerticalLift

/-!
# Smooth projectivization with local sections

The geometry is encoded by the ordinary smooth quotient map on the
punctured tangent bundle and local smooth sections of that map. This
implies regularity of the base projection and of the induced dynamics.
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

variable {r : ℕ∞ω}

/-- The value on a representative. -/
def onBundle (k : ℕ) {N M : Type} [MetricSpace M] [ChartedSpace E(k) M]
    [IsManifold I(k) ∞ M] (J : ∀ x : M, TangentSpace I(k) x → N)
    (p : TangentBundle I(k) M) : N := J p.1 p.2

/-- A geometric model for the projective tangent bundle, without dynamical data. -/
structure ProjectiveModel (d k : ℕ) (r : ℕ∞ω) {N M : Type} [MetricSpace M] [ChartedSpace E(k) M]
    [IsManifold I(k) ∞ M] [MetricSpace N] [ChartedSpace E(d) N]
    (proj : N → M) (J : ∀ x : M, TangentSpace I(k) x → N) : Prop where
  regularity : 1 ≤ r
  over : ∀ x v, v ≠ 0 → proj (J x v) = x
  same_line : ∀ x v w, v ≠ 0 → w ≠ 0 → (J x v = J x w ↔ ∃ t : ℝ, t • w = v)
  smooth : ∀ p : TangentBundle I(k) M, p.2 ≠ 0 →
    ContMDiffAt I(k).tangent I(d) r (onBundle k J) p
  sections : ∀ z, ∃ s : N → TangentBundle I(k) M, ContMDiffAt I(d) I(k).tangent r s z ∧
    ∀ᶠ y in 𝓝 z, (s y).2 ≠ 0 ∧ onBundle k J (s y) = y

namespace ProjectiveModel

omit [RiemannianBundle TX(k,M)] in
theorem projection (P : ProjectiveModel d k r proj J) : ContMDiff I(d) I(k) r proj := by
  intro z
  obtain ⟨s, hs, he⟩ := P.sections z
  have hproj : ContMDiff I(k).tangent I(k) r (TotalSpace.proj : TangentBundle I(k) M → M) :=
    Bundle.contMDiff_proj TX(k,M)
  apply ((hproj _).comp _ hs).congr_of_eventuallyEq
  filter_upwards [he] with y hy
  exact (congrArg proj hy.2.symm).trans (P.over _ _ hy.1)

omit [RiemannianBundle TX(k,M)] in
private theorem representative (P : ProjectiveModel d k r proj J)
    {p : TangentBundle I(k) M} (hp : p.2 ≠ 0) {x : M} {w : TangentSpace I(k) x}
    (hw : w ≠ 0) (he : onBundle k J p = J x w) :
    let u := (trivializationAt E(k) TX(k,M) x).symmL ℝ x
      ((trivializationAt E(k) TX(k,M) x) p).2
    u ≠ 0 ∧ u ∈ Submodule.span ℝ {w} := by
  rcases p with ⟨y, v⟩
  have hxy : y = x := (P.over _ _ hp).symm.trans ((congrArg proj he).trans (P.over _ _ hw))
  subst y
  let t := trivializationAt E(k) TX(k,M) x
  have hx : x ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have he' : t.symmL ℝ x (t (⟨x, v⟩ : TangentBundle I(k) M)).2 = v := by
    rw [t.apply_eq_prod_continuousLinearEquivAt ℝ x hx,
      ← t.symm_continuousLinearEquivAt_eq' hx]
    exact (t.continuousLinearEquivAt ℝ x hx).symm_apply_apply _
  exact he'.symm ▸ And.intro hp (Submodule.mem_span_singleton.mpr ((P.same_line _ _ _ hp hw).mp he))

/-- Total-space sections supply the local representatives in fixed fibers. -/
theorem bundle (P : ProjectiveModel d k r proj J) : ProjectiveBundle d k proj J := by
  refine ⟨fun p hp => (P.smooth p hp).of_le P.regularity, P.over, ?_, ?_, ?_⟩
  · intro x v hv t ht
    exact (P.same_line _ _ _ (smul_ne_zero ht hv) hv).mpr ⟨t, rfl⟩
  · intro z
    obtain ⟨s, _, he⟩ := P.sections z
    obtain ⟨hn, hz⟩ := he.self_of_nhds
    have hrep (p : TangentBundle I(k) M) (hp : p.2 ≠ 0) (h : onBundle k J p = z) :
        ∃ v : TangentSpace I(k) (proj z), v ≠ 0 ∧ J (proj z) v = z := by
      rcases p with ⟨x, v⟩
      have h' : proj z = x := (congrArg proj h.symm).trans (P.over _ _ hp)
      rw [h']
      exact ⟨v, hp, h⟩
    exact hrep _ hn hz
  · intro x v hv
    obtain ⟨s, hs, he⟩ := P.sections (J x v)
    obtain ⟨hn, hz⟩ := he.self_of_nhds
    let t := trivializationAt E(k) TX(k,M) x
    let g := fun y => t.symmL ℝ x (t (s y)).2
    have hpr : (s (J x v)).1 = x :=
      (P.over _ _ hn).symm.trans ((congrArg proj hz).trans (P.over _ _ hv))
    have ht : s (J x v) ∈ t.source := t.mem_source.mpr (by
      rw [hpr]
      exact FiberBundle.mem_baseSet_trivializationAt' x)
    have hc : ContMDiffAt I(k).tangent (I(k).prod I(k)) 1 t (s (J x v)) :=
      t.contMDiffAt ht
    have hgd : MDifferentiableAt I(d) 𝓘(ℝ, TangentSpace I(k) x) g (J x v) := by
      exact (t.symmL ℝ x).mdifferentiableAt.comp _
        ((hc.comp _ (hs.of_le P.regularity)).snd.mdifferentiableAt one_ne_zero)
    refine ⟨g, hgd, (P.representative hn hv hz).1, ?_⟩
    filter_upwards [he] with y hy w hw hw'
    exact (P.representative hy.1 hw (hy.2.trans hw'.symm)).2

variable {f : M ≃ M}

/-- A base map of class `r+1` induces a projective action of class `r`. -/
theorem forward_smooth (P : ProjectiveModel d k r proj J)
    (hf : ContMDiff I(k) I(k) (r+1) f) (hi : ContMDiff I(k) I(k) 1 f.symm) :
    ContMDiff I(d) I(d) r (P.bundle.forward f) := by
  intro z
  obtain ⟨s, hs, he⟩ := P.sections z
  have hf' : ContMDiff I(k) I(k) 1 f := hf.of_le (P.regularity.trans le_self_add)
  obtain ⟨hn, _⟩ := he.self_of_nhds
  have ht := hf.contMDiff_tangentMap (m := r) le_rfl
  have hn' : (tangentMap I(k) I(k) f (s z)).2 ≠ 0 :=
    (map_ne_zero_iff _ (tangent_injective hf' hi _)).mpr hn
  apply ((P.smooth _ hn').comp (f := tangentMap I(k) I(k) f ∘ s) z ((ht _).comp z hs)).congr_of_eventuallyEq
  filter_upwards [he] with y hy
  exact (congrArg (P.bundle.forward f) hy.2.symm).trans (P.bundle.forward_ray hf' hi hy.1)

/-- The projectivized derivative as a genuine diffeomorphism. -/
def diffeo (P : ProjectiveModel d k r proj J) (f : M ≃ₘ^(r+1)⟮I(k), I(k)⟯ M) :
    N ≃ₘ^r⟮I(d), I(d)⟯ N := by
  have hl : 1 ≤ r+1 := P.regularity.trans le_self_add
  exact ⟨P.bundle.lift (f := f.toEquiv) (f.contMDiff.of_le hl) (f.symm.contMDiff.of_le hl),
    P.forward_smooth (f := f.toEquiv) f.contMDiff (f.symm.contMDiff.of_le hl),
    P.forward_smooth (f := f.symm.toEquiv) f.symm.contMDiff (f.contMDiff.of_le hl)⟩

theorem diffeo_action (P : ProjectiveModel d k r proj J)
    (f : M ≃ₘ^(r+1)⟮I(k), I(k)⟯ M) :
    RayAction k (P.diffeo f).toEquiv f.toEquiv J := by
  have hl : 1 ≤ r+1 := P.regularity.trans le_self_add
  exact P.bundle.lift_action (f := f.toEquiv)
    (f.contMDiff.of_le hl) (f.symm.contMDiff.of_le hl)

end ProjectiveModel
end
end LedrappierYoung.Vertical
