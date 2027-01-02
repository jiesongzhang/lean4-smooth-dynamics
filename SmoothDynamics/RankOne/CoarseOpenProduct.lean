/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarseRealization
public import SmoothDynamics.RankOne.CoarseLinearPair
public import SmoothDynamics.RankOne.CoarseOpenAxes

/-!
# Open local products of opposite stable atlases

The inverse function theorem applies in logarithmic coordinates.
The two changes of parameter transfer openness through the marking.
-/

@[expose] public section

open Bundle Function Metric Filter Topology Set Multiplicative
open scoped Bundle ContDiff Manifold

namespace SmoothDynamics.RankOne.Coarse

open HomogeneousSpace

variable {k : ℕ} {U G M E H : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [Group G] [TopologicalSpace G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
    [AddAction (Fin k → ℤ) M] {Λ : Subgroup G}

namespace Realization

variable (R : Realization I M k Λ U)

variable [DiscreteTopology Λ] [CompactSpace M] [I.Boundaryless] [FiniteDimensional ℝ E]
    [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {a : Fin k → ℤ}
    [IsTopologicalGroup G] [FiniteDimensional ℝ U]

theorem model_atlas (ha : IsAnosov I (R.α a)) (V : Submodule ℝ U)
    (hf : ∀ x, x ∈ V ↔ Tendsto (fun n : ℕ ↦ (R.A (ofAdd a))^[n] x) atTop (𝓝 0)) :
    StableAtlas (R.α a).toEquiv (fun x (z : V) ↦ (markedTranslations Λ R.m).act (R.expY z) x) := by
  obtain ⟨V', C, _, _, _, hc, hs, hfull⟩ :=
    exists_stable_summand (A := R.A) (a := a) (R.hyperbolic ha)
  have h : V = V' := SetLike.ext fun v ↦ (hf v).trans (hfull v).symm
  subst V'
  let q := fun x (z : V) ↦ (markedTranslations Λ R.m).act (R.expY z) x
  have Q : StableAtlas (R.α a).toEquiv q :=
    StableAtlas.of_marking Λ R.m (R.α a).toEquiv.injective (R.ρ a) (R.continuous_model a)
      (R.marked a) R.expY R.zero (R.linear a) (i := fun z : V ↦ (z : U))
      IsEmbedding.subtypeVal rfl (hc (ofAdd a)) hs (fun v hv ↦ ⟨⟨v, (hfull v).mpr hv⟩, rfl⟩)
  exact Q

variable {J K : Type*} [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    {p : M → J → M} {q : M → K → M}

/-- Every neighborhood of the pair of origins covers a neighborhood
of the center under the two successive leaf maps. -/
theorem open_product (ha : IsAnosov I (R.α a)) (hb : IsAnosov I (R.α (-a)))
    (P : StableAtlas (R.α a).toEquiv p) (Q : StableAtlas (R.α (-a)).toEquiv q)
    (x : M) (s : Set (J × K)) (hs : s ∈ 𝓝 0) :
    (fun z : J × K ↦ q (p x z.1) z.2) '' s ∈ 𝓝 x := by
  obtain ⟨V, W, L, hL, hv, hw, _⟩ :=
    exists_stable_pair (A := R.A) (a := a) (R.hyperbolic ha)
  let := FiniteDimensional.proper ℝ V
  let := FiniteDimensional.proper ℝ W
  let := FiniteDimensional.proper ℝ J
  let := FiniteDimensional.proper ℝ K
  let T := markedTranslations Λ R.m
  obtain ⟨u, hu, _, _, hup⟩ := (R.model_atlas ha V hv).charts P
  obtain ⟨v, hv₀, H, _, hvq⟩ := (R.model_atlas hb W hw).charts Q
  let d := fun z : V × W ↦ (u x z.1, v (p x (u x z.1)) z.2)
  have hdc : Continuous d := by
    have hu' : Continuous (fun z : V × W ↦ u x z.1) := (u x).continuous.comp continuous_fst
    exact hu'.prodMk (H.comp ((P.joint.comp (continuous_const.prodMk hu')).prodMk continuous_snd))
  have hd : d 0 = 0 := Prod.ext (hu x) (hv₀ _)
  have ht : d ⁻¹' s ∈ 𝓝 0 := hdc.continuousAt (hd.symm ▸ hs : s ∈ 𝓝 (d 0))
  let f := fun z : V × W ↦ R.expY.symm (R.expY z.1 * R.expY z.2)
  have hf : ContDiff ℝ ∞ f :=
    R.product.comp ((V.subtypeL.contDiff.comp contDiff_fst).prodMk
      (W.subtypeL.contDiff.comp contDiff_snd))
  have hz : f 0 = 0 := by
    change R.expY.symm (R.expY 0 * R.expY 0) = 0
    rw [R.zero, mul_one, ← R.zero, Homeomorph.symm_apply_apply]
  have hsum (z : V × W) : f (z.1, 0) + f (0, z.2) = L z := by
    change R.expY.symm (R.expY z.1 * R.expY 0) + R.expY.symm (R.expY 0 * R.expY z.2) = _
    rw [R.zero, one_mul, mul_one, Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply, hL]
  have he := R.expY.isOpenMap.image_mem_nhds (open_of_axes f hf L hsum ht)
  rw [hz, R.zero] at he
  have ho := (marked_orbit_local Λ R.m x).isOpenMap.image_mem_nhds he
  change _ ∈ 𝓝 (T.act 1 x) at ho
  rw [T.one] at ho
  apply mem_of_superset ho
  rintro _ ⟨_, ⟨_, ⟨z, hz', rfl⟩, rfl⟩, rfl⟩
  refine ⟨d z, hz', ?_⟩
  change q (p x (u x z.1)) (v (p x (u x z.1)) z.2) = T.act (R.expY (f z)) x
  unfold f
  rw [hvq, hup, Homeomorph.apply_symm_apply, T.mul]

end Realization

end SmoothDynamics.RankOne.Coarse
