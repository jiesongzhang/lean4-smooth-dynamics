import PesinBridge.HolderLift
import PesinBridge.GraphSubordinate
import PesinBridge.TubeTopology

/-!
# The projection in global leaf parameters

A continuous lift exists because of the intrinsic topology at every
point of the two leaves. Lifting through the base immersion then makes
the projection differentiable with locally Hölder differential.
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
  [IsManifold I(k) ∞ M]
  {α β t : ℝ} {proj : N → M} {φ : M → N} {f : M ≃ M} {F : N ≃ N}

/-- Write the bijection as an equivalence of the two parameter spaces. -/
theorem exists_parameter_equiv {U V X Y : Type*} {p : U → X} {q : V → Y}
    {pr : X → Y} (hp : Function.Injective p) (hq : Function.Injective q)
    (hb : BijOn pr (range p) (range q)) :
    ∃ g : U ≃ V, ∀ u, q (g u) = pr (p u) := by
  choose g hg using fun u => show ∃ v, q v = pr (p u) from hb.mapsTo ⟨u, rfl⟩
  have hi : Function.Injective g := by
    intro u v h
    exact hp (hb.injOn ⟨u, rfl⟩ ⟨v, rfl⟩ (by rw [← hg, ← hg, h]))
  have hs : Function.Surjective g := by
    intro v
    obtain ⟨_, ⟨u, rfl⟩, h⟩ := hb.surjOn ⟨v, rfl⟩
    exact ⟨u, hq ((hg u).trans h)⟩
  exact ⟨Equiv.ofBijective g ⟨hi, hs⟩, hg⟩

variable {P : ImmersedLeaf I(d) N β} {L : ImmersedLeaf I(k) M α}

omit [IsManifold I(k) ∞ M] in
theorem continuous_parameter_lift {K : ℝ≥0} (hK : LipschitzWith K proj)
    (hfac : Function.Semiconj proj F f)
    (hP : TubeTopology F t P.param) (hL : TubeTopology f t L.param)
    {g : E(P.dim) → E(L.dim)} (hg : ∀ u, L.param (g u) = proj (P.param u)) :
    Continuous g := by
  refine continuous_iff_continuousAt.mpr fun u W hW => ?_
  obtain ⟨R, hR, hcov⟩ := (hL (g u)).1 W hW
  rw [hg] at hcov
  obtain ⟨r, hr, hmap⟩ := exists_tube_mapsTo_of_factor hK hfac (P.param u) t hR
  change g ⁻¹' W ∈ 𝓝 u
  refine mem_of_superset ((hP u).2 r hr) ?_
  intro v hv
  obtain ⟨w, hw, he⟩ := hcov (hmap hv)
  rwa [mem_preimage, L.injective ((hg v).trans he.symm)]

set_option maxHeartbeats 800000 in
/-- Regularity of the continuous lift, with the smaller Hölder exponent. -/
theorem holder_parameter_lift (hα : 0 < α) (hα' : α ≤ 1)
    (hβ : 0 < β) (hβ' : β ≤ 1) (hp : IsC1PlusHolder I(d) I(k) β proj)
    {g : E(P.dim) → E(L.dim)} (hc : Continuous g)
    (hg : ∀ u, L.param (g u) = proj (P.param u)) (u : E(P.dim)) :
    ContDiffAt ℝ 1 g u ∧ LocHolderAt (fderiv ℝ g) (min α β) u := by
  let c := extChartAt I(k) (L.param (g u))
  have he : ContMDiffAt I(k) I(k) ∞ c (L.param (g u)) := contMDiffAt_extChartAt
  have he' : ContMDiffAt I(k) I(k) ∞ c ((proj ∘ P.param) u) := by
    rw [Function.comp_apply, ← hg]
    exact he
  have hi : Function.Injective (mfderiv I(L.dim) I(k) (c ∘ L.param) (g u)) := by
    rw [mfderiv_comp _ (he.mdifferentiableAt (by simp))
      ((L.holder.1 _).mdifferentiableAt one_ne_zero)]
    exact (isInvertible_mfderiv_extChartAt (mem_extChartAt_source (I := I(k)) (L.param (g u)))).injective.comp
      (L.immersion (g u))
  rw [mfderiv_eq_fderiv] at hi
  obtain ⟨h₁,h₂⟩ := holder_in_smooth_coordinates hα.le hα' L.holder he
  obtain ⟨h₃,h₄⟩ := holder_in_smooth_coordinates hβ.le hβ' (hp.comp hβ.le P.holder) he'
  have h : proj ∘ P.param = L.param ∘ g := funext fun v => (hg v).symm
  rw [h] at h₃ h₄
  exact holder_of_lift (hc.continuousAt) h₁ hi h₂ h₃ h₄
    (le_min hα.le hβ.le) ((min_le_left α β).trans hα') (min_le_left _ _) (min_le_right _ _)

end InvariantGraphs
