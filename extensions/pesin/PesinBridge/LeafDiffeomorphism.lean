import PesinBridge.LeafLift
import PesinBridge.LowerDerivative
import PesinBridge.TubeLower
import PesinBridge.CenterLower

/-!
# Diffeomorphisms on entire fast leaves

A lower Lipschitz estimate in a tube gives a nonsingular derivative
at each parameter, including points that need not be recurrent.
-/

open Filter Topology MeasureTheory Set Bundle Manifold
open scoped ContDiff Manifold NNReal
open SmoothDynamics.Pesin RenormalisationCLT.Pesin RenormalisationCLT.PesinUnstable.Charts

namespace InvariantGraphs

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "R(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

variable {d k : ℕ} {N M : Type}
  [MetricSpace N] [ChartedSpace E(d) N] [MetricSpace M] [ChartedSpace E(k) M]
  [IsManifold I(d) ∞ N] [IsManifold I(k) ∞ M]
  [RiemannianBundle R(d,N)] [RiemannianBundle R(k,M)]
  {α β t : ℝ} {proj : N → M} {φ : M → N} {f : M ≃ M} {F : N ≃ N}

/-- Both directions of the equivalence are C¹ with locally Hölder differential. -/
def HolderEquiv {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (γ : ℝ) (g : U ≃ V) : Prop :=
  (∀ u, ContDiffAt ℝ 1 g u ∧ LocHolderAt (fderiv ℝ g) γ u) ∧
    ∀ v, ContDiffAt ℝ 1 g.symm v ∧ LocHolderAt (fderiv ℝ g.symm) γ v

variable [IsContMDiffRiemannianBundle I(d) ∞ E(d) R(d,N)] [IsRiemannianManifold I(d) N]
  [IsContMDiffRiemannianBundle I(k) ∞ E(k) R(k,M)] [IsRiemannianManifold I(k) M]
  {P : ImmersedLeaf I(d) N β} {L : ImmersedLeaf I(k) M α}

set_option maxHeartbeats 1200000 in
/-- A lower metric bound at every leaf point makes the parameter lift
a global diffeomorphism, with no assumption on other orbits. -/
theorem holder_equiv_of_tubeLower {K : ℝ≥0} (hα : 0 < α) (hα' : α ≤ 1)
    (hβ : 0 < β) (hβ' : β ≤ 1) (hK : LipschitzWith K proj)
    (hp : IsC1PlusHolder I(d) I(k) β proj) (hfac : Function.Semiconj proj F f)
    (hP : TubeTopology F t P.param) (hL : TubeTopology f t L.param)
    (hd : P.dim = L.dim) (hb : BijOn proj (range P.param) (range L.param))
    (hl : ∀ u, ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ TubeLower F proj t r C (P.param u)) :
    ∃ g : E(P.dim) ≃ E(L.dim), (∀ u, L.param (g u) = proj (P.param u)) ∧
      HolderEquiv (min α β) g := by
  obtain ⟨g, hg⟩ := exists_parameter_equiv P.injective L.injective hb
  have hc := continuous_parameter_lift hK hfac hP hL hg
  have hh := holder_parameter_lift hα hα' hβ hβ' hp hc hg
  refine ⟨g, hg, hh, holder_symm_of_bijective g (le_min hα.le hβ.le) (fun u => ?_)⟩
  refine ⟨(hh u).1, (hh u).2, ?_⟩
  have hdim : Module.finrank ℝ E(P.dim) = Module.finrank ℝ E(L.dim) := by
    rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, hd]
  suffices hi : Function.Injective (fderiv ℝ g u) from
    ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ g u).toLinearMap) hdim).mp hi⟩
  obtain ⟨r, C, hr, hC, hlow⟩ := hl u
  obtain ⟨A, hA, hsrc⟩ := immersed_lower P u
  obtain ⟨B, hB, htgt⟩ := immersed_upper L (g u)
  have hu : u ∈ P.param ⁻¹' Tube F t r (P.param u) :=
    mem_of_mem_nhds ((hP u).2 r hr)
  refine injective_deriv_of_lower ((hh u).1.differentiableAt one_ne_zero)
    (show 0 ≤ A * (C * B) by positivity) ?_
  filter_upwards [hsrc, hc.continuousAt.eventually htgt, (hP u).2 r hr] with v hv hw hvr
  have h := hlow _ hvr _ hu
  rw [← hg, ← hg] at h
  rw [mul_assoc, mul_assoc]
  exact hv.trans (mul_le_mul_of_nonneg_left (h.trans
    (mul_le_mul_of_nonneg_left hw hC.le)) hA.le)

end InvariantGraphs
