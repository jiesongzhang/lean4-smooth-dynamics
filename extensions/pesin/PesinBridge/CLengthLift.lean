import PesinBridge.CLength
import PesinBridge.TubeDistance
import PesinBridge.TubeTopology
import Mathlib.Topology.Connected.Clopen

/-!
# Lifting intrinsic paths to leaf parameters

A path continuous in the backward tube topology stays on a single
branch through every parameter. Whenever the whole finite-tube class
is parametrized, such paths are precisely paths continuous in the
immersed parametrization. Their ambient Lipschitz bounds do not change.
-/

open Set Filter Topology Metric

namespace InvariantGraphs

variable {X U : Type*} [MetricSpace X] [TopologicalSpace U]
    {f : X ≃ X} {t r : ℝ} {x y : X} {P : U → X}

private theorem connected_in_tube {V : Type*} [TopologicalSpace V] [PreconnectedSpace V]
    {g : V → X} (hg : ∀ u : V, ∀ R > 0, ∀ᶠ v in 𝓝 u, g v ∈ Tube f t R (g u))
    (a b : V) : ∃ R : ℝ, g b ∈ Tube f t R (g a) := by
  let A := {w : V | ∃ R : ℝ, g w ∈ Tube f t R (g a)}
  have ho : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    rintro u ⟨R,hR⟩
    filter_upwards [hg u 1 one_pos] with v hv
    exact ⟨R+1,tube_add hR hv⟩
  have hc : IsClosed A := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro u hu
    filter_upwards [hg u 1 one_pos] with v hv
    rintro ⟨R,hR⟩
    exact hu ⟨R+1,tube_add hR (tube_symm hv)⟩
  have ha : A.Nonempty := ⟨a,0,fun i => by simp⟩
  have hall := (isClopen_iff.mp (show IsClopen A from ⟨hc,ho⟩)).resolve_left ha.ne_empty
  exact (show b ∈ A from hall.symm ▸ mem_univ _)

theorem leafBall_subset_tube_class (h : y ∈ leafBall f t r x) :
    ∃ R : ℝ, y ∈ Tube f t R x := by
  obtain ⟨γ,rfl,rfl,_,hc⟩ := h
  let S := Icc (0 : ℝ) 1
  let : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  refine connected_in_tube (g := fun u : S => γ u) ?_
    ⟨0,left_mem_Icc.mpr zero_le_one⟩ ⟨1,right_mem_Icc.mpr zero_le_one⟩
  intro u R hR
  have hval : Tendsto (fun v : S => (v : ℝ)) (𝓝 u) (𝓝[S] (u : ℝ)) := by
    exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      continuous_subtype_val.continuousAt (Eventually.of_forall fun v => v.property)
  exact hval.eventually (hc u u.property R hR)

/-- Parametric description of the intrinsic ball. Its path is continuous
in the parameter space and traverses the immersion with speed bounded
in the ambient distance by a constant strictly smaller than r. -/
def parametricBall (P : U → X) (r : ℝ) (u : U) : Set X :=
  {y | ∃ g : ℝ → U, g 0 = u ∧ P (g 1) = y ∧ ContinuousOn g (Icc 0 1) ∧
    ∃ L : ℝ, 0 ≤ L ∧ L < r ∧ ∀ v ∈ Icc (0:ℝ) 1, ∀ w ∈ Icc (0:ℝ) 1,
      dist (P (g v)) (P (g w)) ≤ L * dist v w}

theorem TubeTopology.parametricBall_subset (hp : TubeTopology f t P) (r : ℝ) (u : U) :
    parametricBall P r u ⊆ leafBall f t r (P u) := by
  rintro y ⟨g,h₀,h₁,hc,hl⟩
  refine ⟨P ∘ g,congrArg P h₀,h₁,hl,?_⟩
  intro v hv R hR
  exact (hc v hv).eventually ((hp (g v)).2 R hR)

theorem TubeTopology.leafBall_eq_parametricBall [PreconnectedSpace U]
    (hp : TubeTopology f t P) (hinj : Function.Injective P) {u₀ : U}
    (hcov : ∀ R : ℝ, Tube f t R (P u₀) ⊆ range P) (r : ℝ) (u : U) :
    leafBall f t r (P u) = parametricBall P r u := by
  let : Nonempty U := ⟨u⟩
  apply Subset.antisymm _ (hp.parametricBall_subset _ _)
  intro y hy
  obtain ⟨R,hR⟩ := connected_in_tube (g := P) (fun z D hD => (hp z).2 D hD) u₀ u
  obtain ⟨γ',h₀',h₁',hl,ht⟩ := hy
  let g := Function.invFun P ∘ γ'
  have hleft := Function.leftInverse_invFun hinj
  have heq (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) : P (g v) = γ' v := by
    let S := Icc (0 : ℝ) 1
    let : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
    have ht' (a : S) (D : ℝ) (hD : 0 < D) :
        ∀ᶠ b : S in 𝓝 a, γ' b ∈ Tube f t D (γ' a) := by
      have hval : Tendsto (fun b : S => (b : ℝ)) (𝓝 a) (𝓝[S] (a : ℝ)) := by
        exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          continuous_subtype_val.continuousAt (Eventually.of_forall fun b => b.property)
      exact hval.eventually (ht a a.property D hD)
    obtain ⟨d,hd⟩ := connected_in_tube (g := fun w : S => γ' w) ht'
      ⟨0,left_mem_Icc.mpr zero_le_one⟩ ⟨v,hv⟩
    change γ' v ∈ Tube f t d (γ' 0) at hd
    rw [h₀'] at hd
    obtain ⟨w,hw⟩ := hcov _ (tube_add hR hd)
    exact (congrArg P ((congrArg (Function.invFun P) hw.symm).trans (hleft w))).trans hw
  refine ⟨g,by simp only [g,Function.comp_apply,h₀',hleft u],
    (heq _ (right_mem_Icc.mpr zero_le_one)).trans h₁',?_,?_⟩
  · intro v hv U' hU'
    obtain ⟨D,hD,hsub⟩ := (hp (g v)).1 U' hU'
    rw [heq v hv] at hsub
    change ∀ᶠ w in 𝓝[Icc (0:ℝ) 1] v, g w ∈ U'
    filter_upwards [self_mem_nhdsWithin,ht v hv D hD] with w hw h
    obtain ⟨a,ha,ha'⟩ := hsub h
    exact (hinj (ha'.trans (heq w hw).symm)) ▸ ha
  · obtain ⟨L,hL,hL',hl'⟩ := hl
    refine ⟨L,hL,hL',?_⟩
    intro v hv w hw
    rw [heq v hv,heq w hw]
    exact hl' v hv w hw

end InvariantGraphs
