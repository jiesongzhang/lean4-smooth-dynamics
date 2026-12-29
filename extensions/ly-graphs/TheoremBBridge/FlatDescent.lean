import TheoremBBridge.FlatQuotient

/-!
# Descending a lattice automorphism

The image of an additive local chart at zero is an open subgroup.
On a connected quotient this supplies every lift needed to descend
a linear equivalence preserving the lattice in both directions.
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
open RenormalisationCLT.Pesin InvariantGraphs InvariantGraphs.CenterArc
open LedrappierYoung.StrongArc

variable {M V : Type} [MetricSpace M] [ChartedSpace E(3) M] [IsManifold I(3) ∞ M]
    [RiemannianBundle TX(3,M)] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup M]

namespace FlatQuotient

variable {Q : SmoothFrame 3 M V} (B : FlatQuotient Q) [CompactSpace M]


variable [ConnectedSpace M]

theorem surjective : Function.Surjective B.proj := by
  obtain ⟨δ,hδ,hd⟩ := B.small_difference
  have tr {x y : M} (h : dist y x < δ) (hx : x ∈ range B.proj) : y ∈ range B.proj := by
    obtain ⟨p,rfl⟩ := hx
    exact ⟨B.at_zero.localInverse (y - B.proj p) + p, by
      rw [map_add,B.at_zero.localInverse_right_inv (hd _ _ h),sub_add_cancel]⟩
  have hc : IsClopen (range B.proj) := by
    constructor
    rotate_left
    · exact Metric.isOpen_iff.mpr (fun _ hx => ⟨δ,hδ,fun _ hy => tr hy hx⟩)
    · rw [← isOpen_compl_iff]
      refine Metric.isOpen_iff.mpr (fun x hx => ⟨δ,hδ,fun y hy h => hx (tr ?_ h)⟩)
      rw [dist_comm]
      exact hy
  have h := hc.eq_univ (range_nonempty _)
  intro x
  exact show x ∈ range B.proj from h.symm ▸ mem_univ x

omit [CompactSpace M] [ConnectedSpace M] in
theorem agrees (A : V ≃L[ℝ] V)
    (ha : ∀ p, B.proj p = 0 ↔ B.proj (A p) = 0) {x y : V} :
    B.proj (A x) = B.proj (A y) ↔ B.proj x = B.proj y := by
  simpa only [map_sub,sub_eq_zero] using (ha (x-y)).symm

theorem descends (A : V ≃L[ℝ] V)
    (ha : ∀ p, B.proj p = 0 ↔ B.proj (A p) = 0) :
    ∃ g : M ≃ M, Function.Semiconj B.proj A g := by
  choose s hs using B.surjective
  let g : M → M := fun x => B.proj (A (s x))
  have h (p : V) : B.proj (A p) = g (B.proj p) := (B.agrees A ha).mpr (hs _).symm
  have hi : Function.Injective g := by
    intro x y hxy
    exact (hs x).symm.trans (((B.agrees A ha).mp hxy).trans (hs y))
  have ho : Function.Surjective g := by
    intro y
    exact ⟨B.proj (A.symm (s y)),by rw [← h,A.apply_symm_apply,hs]⟩
  exact ⟨Equiv.ofBijective g ⟨hi,ho⟩,h⟩

theorem regular_descended {A : V ≃L[ℝ] V} {g : M → M}
    (h : Function.Semiconj B.proj A g) : ContMDiff I(3) I(3) 1 g := by
  intro x
  obtain ⟨p,rfl⟩ := B.surjective x
  let d : M → M := fun y => y - B.proj p
  have hd : ContMDiff I(3) I(3) 1 d :=
    B.difference.comp (contMDiff_id.prodMk contMDiff_const)
  have hs : d (B.proj p) ∈ B.at_zero.localInverse.source := by
    simpa [d] using B.at_zero.localInverse_mem_source
  have he := B.at_zero.localInverse_open_source.mem_nhds hs
  let l := fun y => B.at_zero.localInverse (d y) + p
  have hl : ContMDiffAt I(3) 𝓘(ℝ,V) 1 l (B.proj p) :=
    ((B.at_zero.contMDiffOn_localInverse.contMDiffAt he).comp _ (hd _)).add contMDiffAt_const
  have hA : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,V) 1 A := contMDiff_iff_contDiff.mpr A.contDiff
  refine ((B.regular.comp hA).contMDiffAt.comp _ hl).congr_of_eventuallyEq ?_
  filter_upwards [hd.continuous.continuousAt.preimage_mem_nhds he] with y hy
  change g y = B.proj (A (l y))
  unfold l
  rw [h _,map_add,B.at_zero.localInverse_right_inv hy]
  simp [d]

end FlatQuotient
end
end LedrappierYoung.Vertical
