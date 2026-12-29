import TheoremBBridge.VerticalSmooth

/-!
# A C¹ projection on the punctured tangent bundle

For a ray projection defined on the actual tangent bundle, differentiability
in the fiber and all upper bounds on the unit sphere follow automatically
on a compact manifold. The proof works with a finite cover by local frames.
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

section Frames

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {d : ℕ} {N : Type}
    [MetricSpace N] [ChartedSpace E(d) N] [RiemannianBundle TX(d,N)]

theorem bound_in_frame (e : V ≃L[ℝ] W) (g : V → N)
    (hg : ∀ u, u ≠ 0 → MDifferentiableAt 𝓘(ℝ, V) I(d) g u)
    (hr : ∀ u, u ≠ 0 → ∀ t : ℝ, 0 < t → g (t • u) = g u)
    {C B : ℝ} (hC : 0 < C) (hB : 0 < B)
    (he : ‖e.toContinuousLinearMap‖ ≤ C ∧ ‖e.symm.toContinuousLinearMap‖ ≤ C)
    (hb : ∀ u, ‖u‖ = 1 → ‖rayDerivative d (g ∘ e.symm) u‖ ≤ B)
    (v : V) (hv : ‖v‖ = 1) : ‖rayDerivative d g v‖ ≤ B * (C*C) := by
  have hn : v ≠ 0 := norm_pos_iff.mp (hv.symm ▸ zero_lt_one)
  have hn' := (map_ne_zero_iff _ e.injective).mpr hn
  have hd (u : W) (hu : u ≠ 0) : MDifferentiableAt 𝓘(ℝ, W) I(d) (g ∘ e.symm) u :=
    (hg _ ((map_ne_zero_iff _ e.symm.injective).mpr hu)).comp _ e.symm.mdifferentiableAt
  have hrad (u : W) (hu : u ≠ 0) (t : ℝ) (ht : 0 < t) :
      (g ∘ e.symm) (t • u) = (g ∘ e.symm) u := by
    rw [Function.comp_apply, map_smul]
    exact hr _ ((map_ne_zero_iff _ e.symm.injective).mpr hu) _ ht
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro w hw
  have h := norm_ray_le hn' hd hrad hb (e w)
  have he' : ‖rayDerivative d (g ∘ e.symm) (e v) (e w)‖ = ‖rayDerivative d g v w‖ := by
    have hne : e.symm.toContinuousLinearMap (e v) ≠ 0 := by simpa using hn
    have heq := norm_ray_linear e.symm.toContinuousLinearMap (hg _ hne) (e w)
    have hcast (a b : V) (ha : a = v) (hb : b = w) :
        ‖rayDerivative d g a b‖ = ‖rayDerivative d g v w‖ := by subst a b; rfl
    exact heq.trans (hcast _ _ (e.symm_apply_apply v) (e.symm_apply_apply w))
  rw [← he']
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ hB.le
  have h1 : ‖e w‖ ≤ C := by
    exact (e.toContinuousLinearMap.le_opNorm w).trans (by rw [hw, mul_one]; exact he.1)
  have h2 : 1 ≤ C * ‖e v‖ := by
    have h' := (e.symm.toContinuousLinearMap.le_opNorm (e v)).trans
      (mul_le_mul_of_nonneg_right he.2 (norm_nonneg _))
    simpa [hv] using h'
  apply (div_le_iff₀ (norm_pos_iff.mpr hn')).mpr
  rw [mul_assoc]
  exact h1.trans (le_mul_of_one_le_right hC.le h2)

end Frames

variable {d k : ℕ} {N M : Type} [MetricSpace M] [ChartedSpace E(k) M]
    [IsManifold I(k) ∞ M] [RiemannianBundle TX(k,M)]
    [MetricSpace N] [ChartedSpace E(d) N] {J : ∀ x : M, TangentSpace I(k) x → N}

/-- C¹ away from the zero section, with no condition on the extension at zero. -/
def SmoothRays (d k : ℕ) {N M : Type} [MetricSpace M] [ChartedSpace E(k) M]
    [IsManifold I(k) ∞ M] [MetricSpace N] [ChartedSpace E(d) N]
    (J : ∀ x : M, TangentSpace I(k) x → N) : Prop :=
  ∀ p : TangentBundle I(k) M, p.2 ≠ 0 →
    ContMDiffAt I(k).tangent I(d) 1 (fun q => J q.1 q.2) p

theorem SmoothRays.diff (h : SmoothRays d k J) (x : M) (v : TangentSpace I(k) x)
    (hv : v ≠ 0) : MDifferentiableAt 𝓘(ℝ, TangentSpace I(k) x) I(d) (J x) v := by
  let s := fun w : TangentSpace I(k) x => TotalSpace.mk' E(k) x w
  have hs : ContMDiffAt 𝓘(ℝ, TangentSpace I(k) x) I(k).tangent 1 s v := by
    rw [Bundle.contMDiffAt_totalSpace_iff]
    refine ⟨contMDiffAt_const, ?_⟩
    let t := trivializationAt E(k) TX(k,M) x
    have hx : x ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
    have hs' : (fun w => (t (s w)).2) = t.continuousLinearMapAt ℝ x := by
      funext w
      exact (t.continuousLinearMapAt_apply_of_mem ℝ hx w).symm
    rw [show (fun w => (t (s w)).2) = _ from hs']
    exact (t.continuousLinearMapAt ℝ x).contMDiff.contMDiffAt
  exact ((h (s v) hv).comp v hs).mdifferentiableAt one_ne_zero

def chartFamily (i : M) (J : ∀ x : M, TangentSpace I(k) x → N)
    (q : M × E(k)) : N :=
  J q.1 ((trivializationAt E(k) TX(k,M) i).symmL ℝ q.1 q.2)

omit [RiemannianBundle TX(k,M)] in
theorem SmoothRays.chart (h : SmoothRays d k J) (i : M)
    {x : M} (hx : x ∈ (trivializationAt E(k) TX(k,M) i).baseSet) {u : E(k)} (hu : u ≠ 0) :
    ContMDiffAt (I(k).prod I(k)) I(d) 1 (chartFamily i J) (x, u) := by
  let t := trivializationAt E(k) TX(k,M) i
  let s := t.toOpenPartialHomeomorph.symm
  have hs : ContMDiffAt (I(k).prod I(k)) I(k).tangent 1 s (x, u) :=
    t.contMDiffAt_symm (t.mem_target.mpr hx)
  have he (y : M) (hy : y ∈ t.baseSet) (w : E(k)) :
      s (y, w) = TotalSpace.mk' E(k) y (t.symmL ℝ y w) := by
    rw [t.symmL_apply hy]
    exact (t.mk_symm hy _).symm
  have hn : (s (x, u)).2 ≠ 0 := by
    rw [he _ hx]
    change t.symmL ℝ x u ≠ 0
    rw [← t.symm_continuousLinearEquivAt_eq' hx]
    exact (map_ne_zero_iff _ (t.continuousLinearEquivAt ℝ x hx).symm.injective).mpr hu
  apply ((h _ hn).comp _ hs).congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.preimage_mem_nhds (t.open_baseSet.mem_nhds hx)] with p hp
  rw [Function.comp_apply, he _ hp]
  rfl

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    [IsContinuousRiemannianBundle E(k) TX(k,M)]
    [IsManifold I(d) 1 N] [RiemannianBundle TX(d,N)]
    [IsContinuousRiemannianBundle E(d) TX(d,N)]

/-- No hypothesis on the distortion of orbit charts is needed for a C¹ ray map. -/
theorem SmoothRays.uniform (h : SmoothRays d k J)
    (hr : ∀ x u, u ≠ 0 → ∀ t : ℝ, 0 < t → J x (t • u) = J x u) :
    ∃ L : ℝ, ∀ x v, ‖v‖ = 1 → ‖rayDerivative d (J x) v‖ ≤ L := by
  let A := SmoothDynamics.Frame.choose k M
  obtain ⟨C, hC, he⟩ := A.bound
  have local_bound (i : M) : ∃ B : ℝ, 0 < B ∧ ∀ x ∈ A.K i, ∀ u, ‖u‖ = 1 →
      ‖rayDerivative d (fun v => chartFamily i J (x, v)) u‖ ≤ B := by
    refine compact_partial_bound (G := chartFamily i J) (A.cls i).isCompact ?_
    intro x hx u hu
    exact h.chart i (A.fits i hx) (norm_pos_iff.mp (hu.symm ▸ zero_lt_one))
  choose B hB hb using local_bound
  obtain ⟨D, hD⟩ := (A.s.finite_toSet.image B).bddAbove
  refine ⟨D * (C*C), fun x v hv => ?_⟩
  have h' : ∀ u, ‖u‖ = 1 →
      ‖rayDerivative d (J x ∘ (A.e x).symm) u‖ ≤ B (A.pick x) := by
    have heq : (J x ∘ (A.e x).symm) = fun v => chartFamily (A.pick x) J (x, v) := by
      unfold Choice.e
      rw [Trivialization.symm_continuousLinearEquivAt_eq]
      rfl
    rw [heq]
    exact hb _ _ (A.hit x)
  exact (bound_in_frame (A.e x) (J x) (h.diff x) (hr x) hC (hB _) (he x) h' v hv).trans
    (mul_le_mul_of_nonneg_right (hD (mem_image_of_mem _ (A.sel x))) (by positivity))

theorem SmoothRays.unitBound (h : SmoothRays d k J)
    (hr : ∀ x u, u ≠ 0 → ∀ t : ℝ, 0 < t → J x (t • u) = J x u) (μ : Measure M) :
    UnitBound d k μ J := by
  obtain ⟨L, hL⟩ := h.uniform hr
  exact ⟨fun _ => L, measurable_const, .of_forall hL⟩

end
end LedrappierYoung.Vertical
