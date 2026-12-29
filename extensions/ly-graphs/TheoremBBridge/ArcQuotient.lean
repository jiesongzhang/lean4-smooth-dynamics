import TheoremBBridge.LiftedStrongArc

/-!
# Arclength arcs on a flat quotient

A local inverse of the covering at the origin gives a common injectivity
radius and local continuous sections around every center. Translation
compatibility of the lifted arcs makes the descent continuous even if
the chosen right inverse is merely a set-theoretic section.
-/

open MeasureTheory Manifold Bundle Filter Module Set
open SmoothDynamics.Frame SmoothDynamics.GrowthTransport
open scoped Topology Manifold

namespace LedrappierYoung.Vertical

noncomputable section

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "TX(" d "," N ")" => (fun z : N => TangentSpace I(d) z)


open scoped ContDiff MeasureTheory
open RenormalisationCLT.Pesin InvariantGraphs
open LedrappierYoung.StrongArc

variable {M V : Type} [MetricSpace M] [ChartedSpace E(3) M] [IsManifold I(3) ∞ M]
    [RiemannianBundle TX(3,M)] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {α : ℝ} {f : C1PlusHolderDiffeo I(3) M α}
    {C : ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}
    {Q : SmoothFrame 3 M V} {z : V →L[ℝ] ℝ}
    {U : ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}
    {arc : M → ℝ → M}




namespace FlatQuotient

variable [AddCommGroup M] (B : FlatQuotient Q)

theorem radius :
    ∃ r > (0:ℝ), ∀ u v : V, ‖u-v‖ ≤ 2*r → B.proj u = B.proj v → u = v := by
  obtain ⟨δ,hδ,he⟩ := Metric.isOpen_iff.mp B.at_zero.localInverse.open_target _
    B.at_zero.localInverse_mem_target
  refine ⟨δ/3,by positivity,?_⟩
  intro u v hd hp
  have h : u-v ∈ B.at_zero.localInverse.target := he (by
    rw [Metric.mem_ball,dist_zero_right]
    linarith)
  have hm : B.proj (u-v) = B.proj 0 := by rw [map_sub,hp,sub_self,map_zero]
  exact sub_eq_zero.mp ((B.at_zero.localInverse_left_inv h).symm.trans
    ((congrArg B.at_zero.localInverse hm).trans
      (B.at_zero.localInverse_left_inv B.at_zero.localInverse_mem_target)))

variable [ConnectedSpace M] [CompactSpace M]

theorem section_at (x : M) :
    ∃ l : M → V, ContinuousAt l x ∧ ∀ᶠ y in 𝓝 x, B.proj (l y) = y := by
  obtain ⟨p,rfl⟩ := B.surjective x
  let d : M → M := fun y => y - B.proj p
  have hd : Continuous d :=
    B.difference.continuous.comp (continuous_id.prodMk continuous_const)
  have hs : d (B.proj p) ∈ B.at_zero.localInverse.source := by
    simpa [d] using B.at_zero.localInverse_mem_source
  have he := B.at_zero.localInverse_open_source.mem_nhds hs
  refine ⟨fun y => B.at_zero.localInverse (d y) + p,
    ((B.at_zero.contMDiffOn_localInverse.contMDiffAt he).continuousAt.comp
      hd.continuousAt).add continuousAt_const,?_⟩
  filter_upwards [hd.continuousAt.preimage_mem_nhds he] with y hy
  rw [map_add,B.at_zero.localInverse_right_inv hy]
  simp [d]

variable {G : V → V} (D : LiftedStrongArc Q B.proj G U)

theorem projected_continuous (s : M → V) (hs : ∀ x, B.proj (s x) = x) :
    Continuous (fun p : M × ℝ => B.proj (D.arc (s p.1) p.2)) := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨l,hl,he⟩ := B.section_at p.1
  have ht : ContinuousAt (fun q : M × ℝ => (l q.1,q.2)) p :=
    (hl.comp continuousAt_fst).prodMk continuousAt_snd
  refine (B.regular.continuous.continuousAt.comp (D.cont.continuousAt.comp ht)).congr ?_
  filter_upwards [continuousAt_fst.eventually he] with q hq
  exact D.desc _ _ (hq.trans (hs _).symm) q.2

omit [ConnectedSpace M] [CompactSpace M] in
theorem projected_velocity (x : V) (s : ℝ) :
    velocity 3 (B.proj ∘ D.arc x) s =
      Q.q (B.proj (D.arc x s)) (deriv (D.arc x) s) := by
  have he : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ,V) (D.arc x) s
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) s).symm 1) =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (D.arc x s)).symm (deriv (D.arc x) s) := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ (D.arc x) s 1 = deriv (D.arc x) s
    rw [fderiv_apply_one_eq_deriv]
  have hd := (D.smooth x).differentiable one_ne_zero s
  rw [velocity,mfderiv_comp s (B.regular.mdifferentiable one_ne_zero _)
    hd.mdifferentiableAt,ContinuousLinearMap.comp_apply,he]
  exact B.differential _ _

omit [ConnectedSpace M] [CompactSpace M] in
theorem chord (p : V) (s t : ℝ) : ‖D.arc p s - D.arc p t‖ ≤ |s-t| := by
  have h := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (f := D.arc p) (C := 1) (fun x _ => (D.smooth p).differentiable one_ne_zero x)
    (fun x _ => (D.speed p x).le) (mem_univ t) (mem_univ s)
  simpa only [one_mul,Real.norm_eq_abs] using h

include D in
theorem projected_arcs (hG : Function.Semiconj B.proj G f.toHomeomorph.symm) :
    ∃ a : M → ℝ → M, Nonempty (StrongArcs 3 f a U) ∧
      Continuous (fun p : M × ℝ => a p.1 p.2) ∧
      ∀ p s, a (B.proj p) s = B.proj (D.arc p s) := by
  choose l hl using B.surjective
  let a (x : M) := B.proj ∘ D.arc (l x)
  have ha (p : V) (s : ℝ) : a (B.proj p) s = B.proj (D.arc p s) :=
    D.desc _ _ (hl _) s
  obtain ⟨r,hr,hi⟩ := B.radius
  refine ⟨a,⟨⟨r,hr,?_,?_,?_,?_,?_,?_⟩⟩,B.projected_continuous D l hl,ha⟩
  · intro x
    simp [a,D.origin,hl]
  · intro x s hs t ht he
    apply D.embedded (l x)
    apply hi _ _ _ he
    refine (B.chord D (l x) s t).trans ?_
    have h := abs_sub s t
    linarith [abs_le.mpr hs,abs_le.mpr ht]
  · intro x s _
    exact (B.regular.comp (contMDiff_iff_contDiff.mpr (D.smooth (l x)))) s
  · intro x s _
    unfold a
    rw [B.projected_velocity D,LinearIsometryEquiv.norm_map,D.speed]
  · intro x s _
    unfold a
    rw [B.projected_velocity D]
    exact D.tangent _ _
  · rintro x _ ⟨_,⟨s,hs,rfl⟩,rfl⟩
    obtain ⟨t,ht,he⟩ := D.back (l x) s
    refine ⟨t,abs_le.mp (ht.trans (abs_le.mpr hs)),?_⟩
    have hx : B.proj (G (l x)) = f.toHomeomorph.symm x := by rw [hG _,hl]
    rw [← hx,ha,← he,hG _]
    rfl

end FlatQuotient
end
end LedrappierYoung.Vertical
