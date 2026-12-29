import TheoremBBridge.SlopeObservation
import TheoremBBridge.SlopeCondition
import TheoremBBridge.SlopeCanonical

/-!
# Constructing the entire moving frame

Pointwise strict ordering of the three line expansions supplies
a uniformly conditioned simultaneous basis. No oriented fields,
basis bounds or independent splitting hypotheses are necessary.
-/

open Set Filter MeasureTheory Manifold Bundle InvariantGraphs TopologicalSpace
open InvariantGraphs.CenterProjective InvariantGraphs.ExampleProjective
open InvariantGraphs.DOscillation RenormalisationCLT.Pesin
open scoped Topology ContDiff

namespace LedrappierYoung.StrongArc

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))
local notation "TX(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

variable {M W : Type} [MetricSpace M] [ChartedSpace V(3) M] [IsManifold I(3) ∞ M]
    [RiemannianBundle TX(3,M)] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {α : ℝ} {f : C1PlusHolderDiffeo I(3) M α}

namespace SmoothFrame

variable (Q : SmoothFrame 3 M W)
    {L : Fin 3 → ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}

include Q in
theorem dimension [Nonempty M] : Module.finrank ℝ W = 3 := by
  obtain ⟨x⟩ := ‹Nonempty M›
  let t := trivializationAt V(3) TX(3,M) x
  let e := t.continuousLinearEquivAt ℝ x (FiberBundle.mem_baseSet_trivializationAt' x)
  exact (Q.q x).toLinearEquiv.finrank_eq.trans
    (e.toLinearEquiv.finrank_eq.trans finrank_euclideanSpace_fin)

/-- Unit columns in the three prescribed lines, allowing every sign. -/
def generators (L : Fin 3 → ∀ x : M, Submodule ℝ (TangentSpace I(3) x))
    (x : M) (p : Fin 3 → W) :=
  ∀ i, ‖p i‖ = 1 ∧ Q.q x (p i) ∈ L i x

theorem closed_generators (hL : ∀ i, InvariantTangentLine 3 f (L i)) :
    IsClosed {v : M × (Fin 3 → W) | Q.generators L v.1 v.2} := by
  have he : {v : M × (Fin 3 → W) | Q.generators L v.1 v.2} =
      ⋂ i, {v : M × (Fin 3 → W) | Q.observation (hL i) v.1 = antipodes (v.2 i)} := by
    ext v
    simp only [Set.mem_ofPred_eq, mem_iInter, generators, Q.observation_eq_iff]
  rw [he]
  exact isClosed_iInter fun i => isClosed_eq
    ((Q.continuous_observation (hL i)).comp continuous_fst)
    (continuous_antipodes.comp ((continuous_apply i).comp continuous_snd))

variable [FiniteDimensional ℝ W]

theorem step_generators (hL : ∀ i, InvariantTangentLine 3 f (L i)) (x : M)
    (p : Fin 3 → W) (hp : Q.generators L x p) :
    ∃ p', Q.generators L (f x) p' ∧ ∀ i,
      Q.action f x (p i) = lineExpansion 3 f (L i) x • p' i := by
  let d := fun i => lineExpansion 3 f (L i) x
  have hd (i) : 0 < d i := (hL i).expansion_pos (T := f.toHomeomorph.toEquiv)
    f.holder.1 f.holder_symm.1 x
  let A := Q.action f x
  have hn (i) : ‖A (p i)‖ = d i := by
    rw [← (Q.q (f x)).norm_map, show A = Q.action f x from rfl,
      Q.action_apply, (hL i).norm_eq _ (hp i).2, LinearIsometryEquiv.norm_map,
      (hp i).1, mul_one]
  refine ⟨fun i => (d i)⁻¹ • A (p i), fun i => ⟨?_,?_⟩, fun i => ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hd _), hn, inv_mul_cancel₀ (hd _).ne']
  · rw [map_smul, show A = Q.action f x from rfl, Q.action_apply]
    exact (L i (f x)).smul_mem _ ((hL i).invariant x _ (hp i).2)
  · exact (smul_inv_smul₀ (hd i).ne' (A (p i))).symm
variable [Nonempty M] [CompactSpace M] [IsContMDiffRiemannianBundle I(3) ∞ V(3) TX(3,M)]

set_option maxHeartbeats 800000 in
theorem exists_lineFrame (hL : ∀ i, InvariantTangentLine 3 f (L i))
    (hs : ∀ x, lineExpansion 3 f (L 0) x < lineExpansion 3 f (L 1) x)
    (hu : ∀ x, 1 ≤ lineExpansion 3 f (L 2) x)
    (hsep : ∀ x, lineExpansion 3 f (L 1) x < lineExpansion 3 f (L 2) x) :
    ∃ E : M → H ≃L[ℝ] W, Nonempty (LineFrame Q f E L) := by
  let : IsContinuousRiemannianBundle V(3) TX(3,M) := by
    obtain ⟨g,hg,hg'⟩ := (inferInstance :
      IsContMDiffRiemannianBundle I(3) ∞ V(3) TX(3,M)).exists_contMDiff
    exact ⟨g,hg.continuous,hg'⟩
  let d := fun x i => lineExpansion 3 f (L i) x
  have hd (x i) : 0 < d x i := (hL i).expansion_pos (T := f.toHomeomorph.toEquiv)
    f.holder.1 f.holder_symm.1 x
  have hc (i) : Continuous (fun x => d x i) := (hL i).continuous_expansion f.holder.1
  have hr := (hc 1).div (hc 2) (fun x => (hd x 2).ne')
  obtain ⟨y, _, hy⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hr.continuousOn
  let q := d y 1 / d y 2
  have hq : 0 < q := div_pos (hd _ _) (hd _ _)
  let A := fun x => (Q.action f x).toContinuousLinearMap
  have P : OrderedColumns (⇑f) A (Q.generators L) d q := by
    exact ⟨fun _ _ hp i => (hp i).1, Q.step_generators hL, hd, hs,
      fun x => (div_le_iff₀ (hd x 2)).mp (hy (mem_univ x)),
      hq.le, (div_lt_one (hd _ _)).mpr (hsep y)⟩
  have hn (x) : ∃ p, Q.generators L x p := by
    choose p hp using fun i => Q.exists_unit (hL i) x
    exact ⟨p,hp⟩
  obtain ⟨E,⟨hE⟩,h⟩ := P.axes (Q.closed_generators hL) hn Q.dimension
  exact ⟨E,⟨hE,hL,fun x i => (h x i).2,hs,hu,fun x => (hsep x).le⟩⟩

end SmoothFrame

end LedrappierYoung.StrongArc
