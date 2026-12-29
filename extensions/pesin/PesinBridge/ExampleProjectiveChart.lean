module

public import Mathlib.Topology.Algebra.Projectivization
public import PesinBridge.ExampleSpectrumDefs

/-!
# The standard affine chart of the real projective plane

We use the quotient topology on real projective space. The embedding
takes v to the line through (v,1), and division by the last homogeneous
coordinate gives its inverse on the chart.
-/

@[expose] public section

open Set Filter Topology Metric
open InvariantGraphs.ExampleVertical

namespace InvariantGraphs.ExampleProjective

noncomputable section

abbrev H := V × ℝ
abbrev Plane := Projectivization ℝ H

theorem affine_ne_zero (v : V) : (v, (1 : ℝ)) ≠ (0 : H) :=
  fun h => one_ne_zero (congrArg Prod.snd h)

def embed (v : V) : Plane := Projectivization.mk ℝ (v,1) (affine_ne_zero v)

theorem continuous_embed : Continuous embed :=
  Projectivization.continuous_mk (continuous_id.prodMk continuous_const) affine_ne_zero

theorem injective_embed : Function.Injective embed := by
  intro v w he
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mp he
  have h : a = 1 := by simpa using congrArg Prod.snd ha
  subst a
  simpa using (congrArg Prod.fst ha).symm

/-- Normalizing a representative with nonzero last coordinate does not
change its projective class. -/
theorem embed_normalize (v : H) (hv : v ≠ 0) (hz : v.2 ≠ 0) :
    embed (v.2⁻¹ • v.1) = Projectivization.mk ℝ v hv := by
  apply (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr
  exact ⟨v.2⁻¹, Prod.ext rfl (inv_mul_cancel₀ hz)⟩

theorem open_embed : IsOpenMap embed := by
  let Y := {v : H // v ≠ 0}
  let b : Y → ℝ := fun v => v.val.2
  let g : Y → V := fun v => v.val.1
  have hb : Continuous b := continuous_subtype_val.snd
  have hg : Continuous g := continuous_subtype_val.fst
  intro U hU
  let W := {v : Y | b v ≠ 0 ∧ (b v)⁻¹ • g v ∈ U}
  have hopen : IsOpen W := by
    refine isOpen_iff_mem_nhds.mpr fun v hv => ?_
    have hc : ContinuousAt (fun u => (b u)⁻¹ • g u) v :=
      (hb.continuousAt.inv₀ hv.1).smul hg.continuousAt
    exact (hb.continuousAt.eventually_ne hv.1).and (hc.preimage_mem_nhds (hU.mem_nhds hv.2))
  have he : embed '' U = Projectivization.mk' ℝ '' W := by
    ext z
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨⟨(v,1), affine_ne_zero v⟩, ⟨one_ne_zero, by simpa [b,g] using hv⟩, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨(b v)⁻¹ • g v, hv.2, embed_normalize v.val v.property hv.1⟩
  rw [he]
  exact Projectivization.isOpenMap_mk' _ hopen

theorem openEmbedding_embed : IsOpenEmbedding embed :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap continuous_embed injective_embed open_embed

def affineChart : OpenPartialHomeomorph V Plane :=
  IsOpenEmbedding.toOpenPartialHomeomorph embed openEmbedding_embed

def coords : Plane → V := affineChart.symm

@[simp] theorem coords_embed (v : V) : coords (embed v) = v :=
  affineChart.left_inv (show v ∈ (univ : Set V) from mem_univ _)

theorem continuousOn_coords : ContinuousOn coords (range embed) := by
  have h : affineChart.target = range embed :=
    IsOpenEmbedding.toOpenPartialHomeomorph_target _ _
  rw [← h]
  exact affineChart.continuousOn_symm

theorem coords_mk (v : H) (hv : v ≠ 0) (hz : v.2 ≠ 0) :
    coords (Projectivization.mk ℝ v hv) = v.2⁻¹ • v.1 := by
  rw [← embed_normalize v hv hz, coords_embed]

/-- Every real projective line admits a representative of norm one,
so the projective plane is a continuous image of a compact sphere. -/
theorem compact_plane : CompactSpace Plane := by
  let S := sphere (0 : H) 1
  have hne : ∀ w : S, (w : H) ≠ 0 := by
    intro w hz
    have h := mem_sphere_zero_iff_norm.mp w.property
    rw [hz, norm_zero] at h
    exact zero_ne_one h
  let q : S → Plane := fun w => Projectivization.mk ℝ (w : H) (hne w)
  have hc : Continuous q := Projectivization.continuous_mk continuous_subtype_val hne
  have hsur : Function.Surjective q := by
    intro w
    induction w using Projectivization.ind with
    | h v hv =>
      have hs : ‖v‖⁻¹ • v ∈ S := by
        apply mem_sphere_zero_iff_norm.mpr
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
      exact ⟨⟨_,hs⟩, (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨‖v‖⁻¹,rfl⟩⟩
  let : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : H) 1)
  exact hsur.compactSpace hc

end

end InvariantGraphs.ExampleProjective
