module

public import Billiards.RestartAnalyticSegment
public import Billiards.RestartAnalyticBuild

/-!
# A grazing sequence for every transverse velocity

Maximize a linear functional perpendicular to the initial velocity. At a
maximizer the velocity is tangent, since otherwise one of the two signed
directions would enter the interior at the maximal height. Approximate
the contact point by interior points and resolve them along the parallel
secants.
-/

@[expose] public section

noncomputable section
namespace Billiards.AnalyticObstruction.Segment

open Billiards.Entropy Filter
open scoped InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {O : Oval E} {v : E} (L : Segment O) (reg : Regular O) (hv : ‖v‖ = 1)
  (ht : L.S.transverse v)

include reg hv ht in
theorem tangent_exists :
    ∃ p ∈ frontier O.body, ⟪v,O.normal p⟫_ℝ = 0 := by
  obtain ⟨e, he, orth⟩ := L.perpendicular hv ht
  have hc : Continuous (fun p : E => ⟪p,e⟫_ℝ) := by fun_prop
  have hn : O.body.Nonempty := ⟨L.a, interior_subset (L.inside _ L.origin)⟩
  obtain ⟨p, hp, hmax⟩ := O.compact.exists_isMaxOn hn hc.continuousOn
  have high : ∀ q ∈ O.body, ⟪q,e⟫_ℝ ≤ ⟪p,e⟫_ℝ := fun _ h => hmax h
  have wall : p ∈ frontier O.body := ⟨subset_closure hp, fun h =>
    (lt_irrefl _ (below_maximum he high h))⟩
  refine ⟨p, wall, ?_⟩
  rcases lt_trichotomy ⟪v,O.normal p⟫_ℝ 0 with h | h | h
  · obtain ⟨t, _, inside⟩ := reg.inward wall h
    have h' := below_maximum he high inside
    rw [inner_add_left, real_inner_smul_left, orth, mul_zero, add_zero] at h'
    exact (lt_irrefl _ h').elim
  · exact h
  · have hneg : ⟪-v,O.normal p⟫_ℝ < 0 := by rw [inner_neg_left]; exact neg_neg_of_pos h
    obtain ⟨t, _, inside⟩ := reg.inward wall hneg
    have h' := below_maximum he high inside
    rw [inner_add_left, real_inner_smul_left, inner_neg_left, orth, neg_zero,
      mul_zero, add_zero] at h'
    exact (lt_irrefl _ h').elim

include ht in
theorem grazing_exists : Nonempty (family reg hv L.a L.b).Grazing := by
  obtain ⟨p, hp, tangent⟩ := L.tangent_exists reg hv ht
  obtain ⟨w, hw, hw'⟩ := L.approximate hp
  choose x t he using fun k => L.decompose ht (w k)
  refine ⟨⟨p, hp, tangent, x, fun k => ?_, ?_⟩⟩
  · change Secant O (L.a + x k • L.b) v
    exact ⟨t k, by rw [← he k]; exact hw k⟩
  · have h : Tendsto (fun k => ⟪w k,O.normal p⟫_ℝ) atTop (𝓝 ⟪p,O.normal p⟫_ℝ) :=
      hw'.inner tendsto_const_nhds
    refine h.congr' (Eventually.of_forall fun k => ?_)
    change ⟪w k,O.normal p⟫_ℝ = ⟪L.a+x k • L.b,O.normal p⟫_ℝ
    rw [he, inner_add_left, real_inner_smul_left, tangent, mul_zero, add_zero]

def grazing (reg : Regular O) (hv : ‖v‖ = 1) (ht : L.S.transverse v) :
    (family reg hv L.a L.b).Grazing := Classical.choice (L.grazing_exists reg hv ht)

end Billiards.AnalyticObstruction.Segment
