/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.JetLimit
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Properness on the contracting leaf

Let `D` be any compact neighborhood of the center. The compact set
`D ∖ f '' interior D` has image disjoint from the origin. For a compact set
of jet coordinates, contraction therefore gives a time after which no
corresponding orbit can meet this set. Since each orbit eventually enters
`D`, all have entered by that same time. This argument does not require an
invariant ball or a bound on the size of the initial neighborhood.
-/

@[expose] public section

open Filter Function Set Topology

namespace SmoothDynamics.RankOne

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {f : X ≃ₜ X} {p : X} {J : X → Y} {T : Y → Y}

/-- Uniform entrance for points whose images lie in a compact set. Compact
convergence of the target iterates and pointwise attraction on the source
suffice. -/
theorem uniform_entrance [T2Space Y] (hsem : Semiconj J f T) (hc : Continuous J)
    (hi : Injective J) (hfix : f p = p)
    (hconv : ∀ x, Tendsto (fun n => f^[n] x) atTop (𝓝 p))
    {D : Set X} (hD : IsCompact D) (hp : D ∈ 𝓝 p)
    {K : Set Y} (hT : ∀ W ∈ 𝓝 (J p), ∀ᶠ n : ℕ in atTop, MapsTo (T^[n]) K W) :
    ∃ N : ℕ, MapsTo (f^[N]) (J ⁻¹' K) D := by
  let B := D \ f '' interior D
  have hB : IsCompact B := hD.diff (f.isOpenMap _ isOpen_interior)
  have hout : J p ∉ J '' B := by
    rintro ⟨x, hx, he⟩
    have hx' : x = p := hi he
    exact hx.2 ⟨p, mem_interior_iff_mem_nhds.mpr hp, hfix.trans hx'.symm⟩
  have hW : (J '' B)ᶜ ∈ 𝓝 (J p) :=
    (hB.image hc).isClosed.isOpen_compl.mem_nhds hout
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hT _ hW)
  refine ⟨N, ?_⟩
  intro x hx
  have hback (k : ℕ) : f^[N + k] x ∈ D → f^[N] x ∈ D := by
    induction k with
    | zero => exact id
    | succ k ih =>
      intro hnext
      apply ih
      have hsmall : T^[N + (k + 1)] (J x) ∉ J '' B :=
        hN _ (Nat.le_add_right N (k + 1)) hx
      rw [← hsem.iterate_right _ x] at hsmall
      have hinner : f^[N + (k + 1)] x ∈ f '' interior D := by
        by_contra h
        exact hsmall ⟨_, ⟨hnext, h⟩, rfl⟩
      obtain ⟨z, hz, he⟩ := hinner
      rw [← Nat.add_assoc, iterate_succ_apply'] at he
      rw [← f.injective he]
      exact interior_subset hz
  have hentry : ∀ᶠ m : ℕ in atTop, f^[m] x ∈ D := (hconv x).eventually hp
  obtain ⟨m, hm, hmx⟩ := ((eventually_ge_atTop N).and hentry).exists
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  exact hback k hmx

/-- An injective equivariant map is proper when the target dynamics contracts
compact sets and the source is locally compact with a global attractor. -/
theorem proper_of_contracting_semiconj [WeaklyLocallyCompactSpace X]
    [T2Space Y] [CompactlyCoherentSpace Y] (hsem : Semiconj J f T) (hc : Continuous J)
    (hi : Injective J) (hfix : f p = p)
    (hconv : ∀ x, Tendsto (fun n => f^[n] x) atTop (𝓝 p))
    (hT : ∀ K : Set Y, IsCompact K → ∀ W ∈ 𝓝 (J p),
      ∀ᶠ n : ℕ in atTop, MapsTo (T^[n]) K W) :
    IsProperMap J := by
  obtain ⟨D, hD, hp⟩ := exists_compact_mem_nhds p
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hc, ?_⟩
  intro K hK
  obtain ⟨N, hN⟩ := uniform_entrance hsem hc hi hfix hconv hD hp (hT K hK)
  refine (hD.image (f.symm.continuous.iterate N)).of_isClosed_subset
    (hK.isClosed.preimage hc) ?_
  have hleft : LeftInverse f.symm f := f.symm_apply_apply
  exact fun x hx => ⟨_, hN hx, hleft.iterate N x⟩

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Decay of the linear operator norms implies uniform contraction on compacta. -/
theorem jet_eventually_mapsTo {A : V ≃L[ℝ] V}
    (hA : Tendsto (fun n : ℕ => ‖(A ^ n).toContinuousLinearMap‖) atTop (𝓝 0))
    (K : Set V) (hK : IsCompact K) (W : Set V) (hW : W ∈ 𝓝 (0 : V)) :
    ∀ᶠ n : ℕ in atTop, MapsTo ((A : V → V)^[n]) K W := by
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hW
  have hlim := hA.mul_const R
  rw [zero_mul] at hlim
  have he (n : ℕ) (v : V) : (A ^ n) v = (A : V → V)^[n] v := by
    induction n generalizing v with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ, iterate_succ_apply]
      exact ih (A v)
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn
  intro v hv
  apply hball
  rw [Metric.mem_ball, dist_zero_right]
  rw [← he]
  exact ((A ^ n).toContinuousLinearMap.le_opNorm_of_le (hR v hv)).trans_lt hn

/-- The topological conclusion of the periodic jet lemma. The linear dynamics
is only required to have powers tending to zero in operator norm. -/
theorem IsJetLimit.isClosedEmbedding [WeaklyLocallyCompactSpace X]
    {A : V ≃L[ℝ] V} {u G : X → V} (hG : IsJetLimit f A u G) (hc : Continuous G)
    (hi : Injective G) (hfix : f p = p) (hz : G p = 0)
    (hconv : ∀ x, Tendsto (fun n => f^[n] x) atTop (𝓝 p))
    (hA : Tendsto (fun n : ℕ => ‖(A ^ n).toContinuousLinearMap‖) atTop (𝓝 0)) :
    IsClosedEmbedding G := by
  refine .of_continuous_injective_isClosedMap hc hi ?_
  refine (proper_of_contracting_semiconj hG.semiconj hc hi hfix hconv ?_).isClosedMap
  rw [hz]
  exact jet_eventually_mapsTo hA

end SmoothDynamics.RankOne
