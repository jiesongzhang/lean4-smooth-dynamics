import TheoremBBridge.CLShadowWindow
import TheoremBBridge.CLQuotient
import TheoremBBridge.CLTolerance
import TheoremBBridge.SurfaceConstruction
import TheoremBBridge.CJDescent
import TheoremBBridge.FlatDescent
import TheoremBBridge.FlatLifts

/-!
# Embedded center circles with continuous frame jets

A small perturbation with a lifted invariant center field and a primitive
period admits a continuous circle action. Its trajectories are regular
C² center curves. No transverse smoothness of the action is required.
-/

open Manifold Bundle Filter Set Topology
open scoped Manifold ContDiff
open RenormalisationCLT.Pesin InvariantGraphs

namespace LedrappierYoung.Vertical
noncomputable section

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "TX(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

open LedrappierYoung.StrongArc LedrappierYoung.StrongArc.Cone
open DiskContraction ProjectiveModel

variable {M W : Type} [MetricSpace M] [ChartedSpace E(3) M] [IsManifold I(3) ∞ M]
    [RiemannianBundle TX(3,M)] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {Q : SmoothFrame 3 M W} [AddCommGroup M]
    {C : ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}
    {r : Fin 3 → ℝ} {a δ γ : ℝ} {p : M → Coeff} {u : M → ℝ → M}

structure CenterCircles (Q : SmoothFrame 3 M W) (f : M ≃ M)
    (C : ∀ x : M, Submodule ℝ (TangentSpace I(3) x))
    (a : ℝ) (u : M → ℝ → M) : Prop where
  continuous : Continuous (fun q : M × ℝ => u q.1 q.2)
  action : ∃ Φ : M → AddCircle a → M, Center.CircleFlow u Φ
  origin : ∀ x, u x 0 = x
  law : ∀ x s t, u (u x s) t = u x (s+t)
  forward : ∀ x s, ∃ t, f (u x s) = u (f x) t
  backward : ∀ x s, ∃ t, f.symm (u x s) = u (f.symm x) t
  smooth : ∀ x, ContMDiff 𝓘(ℝ,ℝ) I(3) 2 (u x)
  tangent : ∀ x t, velocity 3 (u x) t ∈ C (u x t)
  regular : ∀ x t, vel Q (u x) t ≠ 0
  first : Continuous (fun q : M × ℝ => vel Q (u q.1) q.2)
  second : Continuous (fun q : M × ℝ => deriv (vel Q (u q.1)) q.2)

namespace FlatQuotient

set_option maxHeartbeats 1400000

variable (B : FlatQuotient Q) (b : Coeff ≃L[ℝ] W)

theorem descend_center_circles {f : M ≃ M} (hs : Function.Surjective B.proj)
    (hp : Continuous p) (hn : ∀ x, ‖p x‖ = 1)
    (hm : ∀ x, Q.q x (b (p x)) ∈ C x)
    (U : Center.PeriodicFamily (Center.projection B.proj b) f p a u)
    (hj : ∃ j : M → Coeff, Continuous j ∧ ∀ g : ℝ → Coeff,
      (∀ t, HasDerivAt g (p (B.proj (b (g t)))) t) →
      ContDiff ℝ 2 g ∧ ∀ t, HasDerivAt (fun s => p (B.proj (b (g s)))) (j (B.proj (b (g t)))) t) :
    CenterCircles Q f C a u := by
  obtain ⟨j,hj,hj'⟩ := hj
  have hd (x : M) : ContMDiff 𝓘(ℝ,ℝ) I(3) 2 (u x) ∧
      (∀ t, vel Q (u x) t = b (p (u x t))) ∧
      ∀ t, deriv (vel Q (u x)) t = b (j (u x t)) := by
    obtain ⟨w,rfl⟩ := hs x
    obtain ⟨v,rfl⟩ := b.surjective w
    obtain ⟨g,_,hU,hg,_⟩ := U.lift v
    obtain ⟨hsm,hj''⟩ := hj' g hg
    have hu : u (B.proj (b v)) = B.proj ∘ (b ∘ g) := funext hU
    have hv : vel Q (B.proj ∘ (b ∘ g)) = b ∘ p ∘ (B.proj ∘ (b ∘ g)) := by
      funext t
      have he : HasDerivAt (b ∘ g) (b (p (B.proj (b (g t))))) t :=
        b.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hg t)
      exact (B.local_velocity he.differentiableAt).trans he.deriv
    rw [hu,hv]
    refine ⟨B.regular_two.comp (contMDiff_iff_contDiff.mpr (b.contDiff.comp hsm)),
      fun _ => rfl,?_⟩
    intro t
    exact (b.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hj'' t)).deriv
  refine ⟨U.continuous,U.action,U.origin,U.law,U.forward,U.backward,
    fun x => (hd x).1,?_,?_,?_,?_⟩
  · intro x t
    have h := hm (u x t)
    rw [← (hd x).2.1 t,vel,LinearIsometryEquiv.apply_symm_apply] at h
    exact h
  · intro x t
    rw [(hd x).2.1]
    exact b.map_ne_zero_iff.mpr (norm_ne_zero_iff.mp ((hn _).trans_ne one_ne_zero))
  · rw [show (fun q : M × ℝ => vel Q (u q.1) q.2) =
      b ∘ p ∘ (fun q : M × ℝ => u q.1 q.2) from funext fun q => (hd q.1).2.1 q.2]
    exact b.continuous.comp (hp.comp U.continuous)
  rw [show (fun q : M × ℝ => deriv (vel Q (u q.1)) q.2) =
    b ∘ j ∘ (fun q : M × ℝ => u q.1 q.2) from funext fun q => (hd q.1).2.2 q.2]
  exact b.continuous.comp (hj.comp U.continuous)

variable [FiniteDimensional ℝ W] [CompactSpace M] [ConnectedSpace M]

/-- One threshold valid for every measured or unmeasured perturbation
with the chosen lifted pair and a sufficiently close center line. -/
theorem center_circles_window (A : W ≃L[ℝ] W) (r : Fin 3 → ℝ)
    (hΓ : ∀ w, B.proj w = 0 ↔ B.proj (A w) = 0)
    (g₀ : M ≃ M) (hg₀ : Function.Semiconj B.proj A g₀)
    (hA : ∀ i, A (column b i) = r i • column b i)
    (hs : |r 0| < 1) (hc : r 1 = 1) (hf : 1 < |r 2|)
    (ax : Center.Axis (Center.projection B.proj b) a) :
    ∃ ε > (0 : ℝ), ∀ (f : M ≃ₘ^2⟮I(3), I(3)⟯ M)
      {C : ∀ x : M, Submodule ℝ (TangentSpace I(3) x)} (hC : InvariantTangentLine 3 f C),
      (∀ x, ‖(Q.action (C1PlusHolderDiffeo.ofContMDiffTwo f) x).toContinuousLinearMap -
        A.toContinuousLinearMap‖ < ε) →
      (∀ x, dist (Q.observation (f := C1PlusHolderDiffeo.ofContMDiffTwo f) hC x)
        (antipodes (column b 1)) < ε) →
      (∃ v : M → W, Continuous v ∧ ∀ x, B.proj (v x) = f x - g₀ x) →
      ∀ {z : W →L[ℝ] ℝ} (U : FlatLift Q f z) (S : FlatLift Q f.symm z),
      U.proj = B.proj → S.proj = B.proj →
      Function.LeftInverse S.F U.F → Function.RightInverse S.F U.F →
      ∃ u : M → ℝ → M, CenterCircles Q f.toEquiv C a u ∧
        Center.Straightens B.proj b f.toEquiv g₀ u := by
  obtain ⟨d,hd,hr⟩ := B.radius
  obtain ⟨η,hη,hinj⟩ := Center.kernel_threshold b hd hr
  obtain ⟨τ,hτ,hτ'⟩ := Center.circle_tolerance (X := M) b A.toContinuousLinearMap hA hs hc hf ax.pos hη
  obtain ⟨ε,hε,hε'⟩ := center_tolerance Q b A.toContinuousLinearMap r hA hs hc hf
  refine ⟨min ε τ,lt_min hε hτ,?_⟩
  intro f C hC hD hE hv z U S hU hS hl hj
  let g := C1PlusHolderDiffeo.ofContMDiffTwo f
  obtain ⟨⟨p,P,hm⟩,_⟩ := hε' g hC (fun x => (lt_min_iff.mp (hD x)).1)
    (fun x => (lt_min_iff.mp (hE x)).1)
  obtain ⟨δ,γ,H,hδ,hη'⟩ := hτ' (fun x => (Q.action g x).toContinuousLinearMap)
    (fun x => (lt_min_iff.mp (hD x)).2)
  obtain ⟨F,hF,hi,_,hπ,_,hder,_⟩ := B.exists_homeo b f U S hU hS hl hj
  have K : CenterJet.Cover (Center.projection B.proj b) F f.toEquiv (Q.inBasis b g) :=
    ⟨B.regular.continuous.comp b.continuous,f.contMDiff.continuous,
      f.symm.contMDiff.continuous,hF.differentiable one_ne_zero,hi.differentiable one_ne_zero,
      hπ,hder⟩
  have ho := Center.open_quotient b B.regular.continuous B.section_at
  obtain ⟨u,hu⟩ := Center.periodic_family ho ax hinj hF hi K
    (r := r) (δ := δ) (γ := γ) H hη' hc P
  have hc' := B.center_jets b f (p := p) (r := r) (δ := δ) (γ := γ)
    P hc H hδ F hF hi hπ hder
  obtain ⟨v,hv,hv'⟩ := hv
  exact ⟨u,B.descend_center_circles b B.surjective P.cont P.norm hm hu hc',
    Center.straighten b A hA hc hΓ hg₀ ho hη hinj hv hv' hF K H P hu⟩

end FlatQuotient
end
end LedrappierYoung.Vertical

/-!
## Center circles for perturbations of an integral hyperbolic product

The matrix, the frame of periods and the local geometry of the cover
are fixed. Every invariant line sufficiently close to the center is tangent to
regular embedded circles. Their frame speeds and
accelerations are jointly continuous. No invariant measure is used here.
-/

open Manifold Bundle Filter Set Topology
open scoped Manifold ContDiff
open RenormalisationCLT.Pesin InvariantGraphs

namespace LedrappierYoung.Vertical.FlatQuotient
noncomputable section

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "TX(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

open LedrappierYoung.StrongArc LedrappierYoung.StrongArc.Cone
open ProjectiveModel

variable {M W : Type} [MetricSpace M] [ChartedSpace E(3) M] [IsManifold I(3) ∞ M]
    [RiemannianBundle TX(3,M)] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [AddCommGroup M] [CompactSpace M] [ConnectedSpace M]
    {Q : SmoothFrame 3 M W} (B : FlatQuotient Q)

set_option maxHeartbeats 1700000 in
theorem center_circles (b : Coeff ≃L[ℝ] W) (A : W ≃L[ℝ] W)
    (hΓ : ∀ w, B.proj w = 0 ↔ B.proj (A w) = 0) (r : Fin 3 → ℝ)
    (hA : ∀ i, A (column b i) = r i • column b i)
    (hs : |r 0| < 1) (hc : r 1 = 1) (hf : 1 < |r 2|) {a : ℝ}
    (ax : Center.Axis (Center.projection B.proj b) a) :
    ∃ ε > (0 : ℝ), ∀ (f : M ≃ₘ^2⟮I(3), I(3)⟯ M)
      {C : ∀ x : M, Submodule ℝ (TangentSpace I(3) x)} (hC : InvariantTangentLine 3 f C),
      (∀ w, dist (f (B.proj w)) (B.proj (A w)) < ε) →
      (∀ x, ‖(Q.action (C1PlusHolderDiffeo.ofContMDiffTwo f) x).toContinuousLinearMap -
        A.toContinuousLinearMap‖ < ε) →
      (∀ x, dist (Q.observation (f := C1PlusHolderDiffeo.ofContMDiffTwo f) hC x)
        (antipodes (column b 1)) < ε) →
      ∃ (u : M → ℝ → M) (g : M ≃ M), CenterCircles Q f.toEquiv C a u ∧
        Function.Semiconj B.proj A g ∧ Center.Straightens B.proj b f.toEquiv g u := by
  obtain ⟨g,hg⟩ := B.descends A hΓ
  have hz (p : W) : row b 1 (A p) = row b 1 p := by
    have he := diagonal b A.toContinuousLinearMap (r := r) hA (b.symm p) 1
    rw [b.apply_symm_apply,hc,one_mul] at he
    exact he
  obtain ⟨d,hd,hd'⟩ := B.lifts A g (B.regular_descended hg) hg (row b 1) hz
  obtain ⟨δ,hδ,h⟩ := B.center_circles_window b A r hΓ g hg hA hs hc hf ax
  obtain ⟨d',hd₀,hv⟩ := B.displacement g (B.regular_descended hg)
  refine ⟨min (min d d') δ,lt_min (lt_min hd hd₀) hδ,?_⟩
  intro f C hC h₀ h₁ hE
  have hdist (x : M) : dist (f x) (g x) < min d d' := by
    obtain ⟨w,rfl⟩ := B.surjective x
    rw [← hg w]
    exact (lt_min_iff.mp (h₀ w)).1
  obtain ⟨U,S,hU,hS,hi,hj⟩ := hd' f (fun x => (lt_min_iff.mp (hdist x)).1)
  obtain ⟨v,hv,hv'⟩ := hv f (f.contMDiff.of_le (by decide))
    (fun x => (lt_min_iff.mp (hdist x)).2)
  obtain ⟨u,hu,hg'⟩ := h f hC (fun x => (lt_min_iff.mp (h₁ x)).2)
    (fun x => (lt_min_iff.mp (hE x)).2) ⟨v,hv.continuous,hv'⟩ U S hU hS hi hj
  exact ⟨u,g,hu,hg,hg'⟩

end
end LedrappierYoung.Vertical.FlatQuotient
