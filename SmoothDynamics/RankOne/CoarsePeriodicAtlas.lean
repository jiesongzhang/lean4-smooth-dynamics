/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarsePeriodicLeaves
public import SmoothDynamics.RankOne.CoarsePowers
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity

/-!
# Identifying the two full stable charts

A local orbit test together with bounded pullback over one step gives
the same test after any finite initial segment. This yields a uniform
bound for the transition between two charts over every bounded disk.
Compactness then gives joint continuity in both directions, even though
the stable leaves may be dense.
-/

@[expose] public section

open Filter Function Metric Set Topology

namespace SmoothDynamics.RankOne.Coarse

variable {X E J : Type*} [MetricSpace X] [NormedAddCommGroup E] [NormedAddCommGroup J]
    {F : X → X} {p : X → E → X} {q : X → J → X}

/-- A global stable chart with a uniform test on bounded disks. -/
structure StableAtlas (F : X → X) (p : X → E → X) : Prop where
  zero : ∀ x, p x 0 = x
  joint : Continuous (uncurry p)
  inject : ∀ x, Injective (p x)
  approach : ∀ r : ℝ, 0 < r → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∀ x z, ‖z‖ ≤ r → dist (F^[n] x) (F^[n] (p x z)) < ε
  capture : ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, ∃ C : ℝ, ∀ x y,
    Tendsto (fun n ↦ dist (F^[n] x) (F^[n] y)) atTop (𝓝 0) →
    (∀ n ≥ N, dist (F^[n] x) (F^[n] y) < δ) → ∃ z, ‖z‖ ≤ C ∧ p x z = y

namespace StableAtlas

/-- Testing from time zero suffices if one inverse step takes bounded
disks into uniformly bounded disks. -/
theorem of_local (hF : Injective F) (h₀ : ∀ x, p x 0 = x) (hc : Continuous (uncurry p))
    (hi : ∀ x, Injective (p x))
    (ha : ∀ r : ℝ, 0 < r → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ x z, ‖z‖ ≤ r → dist (F^[n] x) (F^[n] (p x z)) < ε)
    {δ B : ℝ} (hδ : 0 < δ)
    (hs : ∀ x y, Tendsto (fun n ↦ dist (F^[n] x) (F^[n] y)) atTop (𝓝 0) →
      (∀ n : ℕ, dist (F^[n] x) (F^[n] y) < δ) → ∃ z, ‖z‖ ≤ B ∧ p x z = y)
    (hb : ∀ r : ℝ, ∃ C : ℝ, ∀ x z, ‖z‖ ≤ r → ∃ u, ‖u‖ ≤ C ∧ F (p x u) = p (F x) z) :
    StableAtlas F p := by
  refine ⟨h₀, hc, hi, ha, δ, hδ, ?_⟩
  intro N
  induction N with
  | zero => exact ⟨B, fun x y hy h ↦ hs x y hy (fun n ↦ h n (Nat.zero_le n))⟩
  | succ N ih =>
    obtain ⟨r, hr⟩ := ih
    obtain ⟨C, hC⟩ := hb r
    refine ⟨C, fun x y hy h ↦ ?_⟩
    obtain ⟨z, hz, he⟩ := hr (F x) (F y) ((tendsto_add_atTop_iff_nat 1).mpr hy)
      (fun n hn ↦ h (n + 1) (Nat.succ_le_succ hn))
    obtain ⟨u, hu, he'⟩ := hC x z hz
    exact ⟨u, hu, hF (he'.trans he)⟩

theorem stable (P : StableAtlas F p) (x : X) (z : E) :
    Tendsto (fun n ↦ dist (F^[n] x) (F^[n] (p x z))) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [P.approach (‖z‖ + 1) (by positivity) ε hε] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
  exact hn x z (le_add_of_nonneg_right zero_le_one)

/-- The coordinate change is uniformly bounded over bounded disks. -/
theorem bounded_transition (P : StableAtlas F p) (Q : StableAtlas F q) (r : ℝ) (hr : 0 < r) :
    ∃ C : ℝ, ∀ x z, ‖z‖ ≤ r → ∃ u, ‖u‖ ≤ C ∧ q x u = p x z := by
  obtain ⟨δ, hδ, hb⟩ := Q.capture
  obtain ⟨N, hn⟩ := eventually_atTop.1 (P.approach r hr δ hδ)
  obtain ⟨C, hc⟩ := hb N
  exact ⟨C, fun x z hz ↦ hc x _ (P.stable x z) (fun n h ↦ hn n h x z hz)⟩

theorem transition (P : StableAtlas F p) (Q : StableAtlas F q) :
    ∃ f : X → E → J, ∀ x z, q x (f x z) = p x z := by
  have h (x : X) (z : E) : ∃ u, q x u = p x z := by
    obtain ⟨C, hc⟩ := P.bounded_transition Q (‖z‖ + 1) (by positivity)
    obtain ⟨u, _, he⟩ := hc x z (le_add_of_nonneg_right zero_le_one)
    exact ⟨u, he⟩
  choose f hf using h
  exact ⟨f, hf⟩

variable [CompactSpace X]

/-- A bounded lift is continuous by injectivity on the compact
family of disks containing it. -/
theorem continuous_transition [ProperSpace J] (P : StableAtlas F p) (Q : StableAtlas F q)
    (f : X → E → J) (hf : ∀ x z, q x (f x z) = p x z) : Continuous (uncurry f) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x, z⟩
  let r := ‖z‖ + 1
  obtain ⟨C, hC⟩ := P.bounded_transition Q r (by unfold r; positivity)
  have hb : ∀ᶠ a : X × E in 𝓝 (x, z), ‖f a.1 a.2‖ ≤ C := by
    have hnear : ∀ᶠ a : X × E in 𝓝 (x, z), ‖a.2‖ < r :=
      continuous_snd.norm.continuousAt.eventually (gt_mem_nhds (lt_add_one _))
    filter_upwards [hnear] with a ha
    obtain ⟨u, hu, he⟩ := hC a.1 a.2 ha.le
    rw [Q.inject a.1 ((hf _ _).trans he.symm)]
    exact hu
  apply tendsto_def.mpr
  intro S hS
  let K := (univ : Set X) ×ˢ (closedBall (0 : J) C ∩ (interior S)ᶜ)
  let T := fun a : X × J ↦ (a.1, q a.1 a.2)
  have hK : IsCompact K :=
    isCompact_univ.prod ((isCompact_closedBall _ _).inter_right isOpen_interior.isClosed_compl)
  have hT : IsClosed (T '' K) := (hK.image (continuous_fst.prodMk Q.joint)).isClosed
  have hx : (x, p x z) ∈ (T '' K)ᶜ := by
    rintro ⟨⟨y, u⟩, ⟨_, _, hu⟩, he⟩
    have hy : y = x := congrArg Prod.fst he
    subst y
    have he' : q x u = p x z := congrArg Prod.snd he
    exact hu ((Q.inject x (he'.trans (hf x z).symm)).symm ▸
      (show f x z ∈ interior S from mem_interior_iff_mem_nhds.mpr hS))
  have hh : ∀ᶠ a : X × E in 𝓝 (x, z), (a.1, p a.1 a.2) ∈ (T '' K)ᶜ :=
    (continuous_fst.prodMk P.joint).continuousAt.eventually (hT.isOpen_compl.mem_nhds hx)
  filter_upwards [hb, hh] with a ha ha'
  change f a.1 a.2 ∈ S
  by_contra h
  apply ha'
  refine ⟨(a.1, f a.1 a.2), ⟨mem_univ _, ?_, fun h' ↦ h (interior_subset h')⟩,
    Prod.ext rfl (hf _ _)⟩
  exact Metric.mem_closedBall.mpr (by rwa [dist_zero_right])

/-- Jointly continuous leaf homeomorphisms without an a priori
continuity hypothesis on the change of coordinates. -/
theorem charts [ProperSpace E] [ProperSpace J] (P : StableAtlas F p) (Q : StableAtlas F q) :
    ∃ κ : X → E ≃ₜ J, (∀ x, κ x 0 = 0) ∧
      Continuous (fun a : X × E ↦ κ a.1 a.2) ∧
      Continuous (fun a : X × J ↦ (κ a.1).symm a.2) ∧
      ∀ x z, q x (κ x z) = p x z := by
  obtain ⟨f, hf⟩ := P.transition Q
  obtain ⟨g, hg⟩ := Q.transition P
  have hc := P.continuous_transition Q f hf
  have hd := Q.continuous_transition P g hg
  let κ : X → E ≃ₜ J := fun x ↦
    { toFun := f x
      invFun := g x
      left_inv := fun z ↦ P.inject x ((hg x _).trans (hf x z))
      right_inv := fun z ↦ Q.inject x ((hf x _).trans (hg x z))
      continuous_toFun := hc.comp (continuous_const.prodMk continuous_id)
      continuous_invFun := hd.comp (continuous_const.prodMk continuous_id) }
  exact ⟨κ, fun x ↦ Q.inject x ((hf x 0).trans ((P.zero x).trans (Q.zero x).symm)), hc, hd, hf⟩

end StableAtlas

end SmoothDynamics.RankOne.Coarse
