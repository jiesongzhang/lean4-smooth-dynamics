/-
Copyright (c) 2026 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamicsErgodic.Project
public import SmoothDynamicsErgodic.ExactFlags

/-!
# Returning the Lyapunov spaces to the tangent fibers

The pure rate test and all multiplicities below concern the Riemannian norm.
The vertical spectrum is read directly from nonzero vectors killed by the
derivative of the projection. No measurable selection of a horizontal
invariant complement is used.
-/

@[expose] public section

noncomputable section

open MeasureTheory ErgodicTheory Bundle Manifold Filter Module
open scoped Topology

namespace SmoothDynamics.Frame

open GrowthTransport MatrixFlags ExactFlags QuotientFlags

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "T(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

variable {X : Type} [MeasurableSpace X] {T : X ≃ᵐ X} {d n : ℕ} {M N : Type}
    [TopologicalSpace M] [MeasurableSpace M] [ChartedSpace E(d) M] [IsManifold I(d) 1 M]
    [RiemannianBundle T(d,M)]
    [TopologicalSpace N] [MeasurableSpace N] [ChartedSpace E(n) N] [IsManifold I(n) 1 N]
    [RiemannianBundle T(n,N)] {φ : X → N} {F : N ≃ N} {f : M ≃ M} {proj : N → M}
    {x : X} {U : ℝ → Submodule ℝ E(n)} {V : ℝ → Submodule ℝ E(d)}

/-- A splitting characterized by two-sided growth in the manifold metric. -/
structure TangentSplitting (n : ℕ) {N : Type} [TopologicalSpace N]
    [ChartedSpace E(n) N] [RiemannianBundle T(n,N)] (F : N ≃ N) (z : N)
    (W : ℝ → Submodule ℝ (TangentSpace I(n) z)) : Prop where
  total : iSup W = ⊤
  indep : iSupIndep W
  test : ∀ r v, v ∈ W r ↔ v = 0 ∨
    HasRate (tangentNorm n F z v) r ∧ HasRate (tangentNorm n F.symm z v) (-r)

/-- Coordinate subspaces transported back to the tangent fiber. -/
def pull (u : Choice n N) (z : N) (U : ℝ → Submodule ℝ E(n)) :=
  (Submodule.orderIsoMapComap (u.e z).symm.toLinearEquiv) ∘ U

theorem mem_pull (u : Choice n N) (z : N) (r : ℝ) (v : TangentSpace I(n) z) :
    v ∈ pull u z U r ↔ u.e z v ∈ U r :=
  Submodule.mem_map_equiv (e := (u.e z).symm.toLinearEquiv) _

theorem rank_pull (u : Choice n N) (z : N) (U : ℝ → Submodule ℝ E(n)) (r : ℝ) :
    finrank ℝ (pull u z U r) = finrank ℝ (U r) :=
  ((u.e z).symm.toLinearEquiv.submoduleMap (U r)).finrank_eq.symm

theorem pull_regular (u : Choice n N)
    (hF : ContMDiff I(n) I(n) 1 F) (hI : ContMDiff I(n) I(n) 1 F.symm)
    (hφ : Function.Semiconj φ T F) (h : Regular T (gen u F ∘ φ) x U) :
    TangentSplitting n F (φ x) (pull u (φ x) U) := by
  let e := Submodule.orderIsoMapComap (u.e (φ x)).symm.toLinearEquiv
  refine ⟨?_, h.indep.map_orderIso e, ?_⟩
  · change (⨆ r, e (U r)) = ⊤
    rw [← e.map_iSup, h.total, e.map_top]
  intro r v
  rw [mem_pull, ← forward_rate_iff u hF hφ, ← backward_rate_iff u hF hI hφ]
  by_cases hz : v = 0
  · simp [hz]
  have hv : u.e (φ x) v ≠ 0 := mt (u.e (φ x)).map_eq_zero_iff.mp hz
  rw [or_iff_right hz]
  refine ⟨fun hm => h.pure _ _ hm hv, ?_⟩
  rintro ⟨h₁, h₂⟩
  obtain ⟨r₁, r₂, h₃, h₄, htest⟩ := h.rates _ hv
  exact htest r (tendsto_nhds_unique h₃.2 h₁.2).le (tendsto_nhds_unique h₄.2 h₂.2).le

/-- Pushforward by the actual manifold derivative at a point. -/
theorem pull_project (u : Choice n N) (l : Choice d M) (z : N)
    (h : ∀ r, (U r).map (mat u l proj z).toLinearMap = V r) (r : ℝ) :
    (pull u z U r).map (mfderiv I(n) I(d) proj z).toLinearMap =
      pull l (proj z) V r := by
  ext w
  rw [mem_pull, ← h r]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨_, (mem_pull u z r v).mp hv, mat_apply _ _ _ _ _⟩
  · rintro ⟨t, ht, he⟩
    refine ⟨(u.e z).symm t, (mem_pull _ _ _ _).mpr ?_, ?_⟩
    · rwa [ContinuousLinearEquiv.apply_symm_apply]
    · apply (l.e _).injective
      change l.e (proj z) (mfderiv I(n) I(d) proj z ((u.e z).symm t)) = _
      rw [← mat_apply u l, ContinuousLinearEquiv.apply_symm_apply]
      exact he

/-- Exponents of actual nonzero vertical vectors under forward iteration. -/
def verticalRates (n d : ℕ) {N M : Type} [TopologicalSpace N] [TopologicalSpace M]
    [ChartedSpace E(n) N] [ChartedSpace E(d) M] [RiemannianBundle T(n,N)]
    (F : N ≃ N) (proj : N → M) (z : N) : Set ℝ :=
  {r | ∃ v : TangentSpace I(n) z, mfderiv I(n) I(d) proj z v = 0 ∧ v ≠ 0 ∧
    HasRate (tangentNorm n F z v) r}

theorem vertical_eq (u : Choice n N) (l : Choice d M)
    (hF : ContMDiff I(n) I(n) 1 F) (hφ : Function.Semiconj φ T F)
    (h : Regular T (gen u F ∘ φ) x U) :
    verticalRates n d F proj (φ x) = {r | ∃ w ∈ LinearMap.ker (mat u l proj (φ x)).toLinearMap,
      w ≠ 0 ∧ lambdaBar (gen u F ∘ φ) T x w = r} := by
  ext r
  constructor
  · rintro ⟨v, hv, hn, hr⟩
    refine ⟨u.e (φ x) v, ?_, mt (u.e _).map_eq_zero_iff.mp hn,
      ((forward_rate_iff u hF hφ x v r).mpr hr).2.limsup_eq⟩
    change mat u l proj (φ x) (u.e (φ x) v) = 0
    rw [mat_apply, hv, map_zero]
  · rintro ⟨w, hw, hn, he⟩
    obtain ⟨v, rfl⟩ := (u.e (φ x)).surjective w
    change mat u l proj (φ x) (u.e (φ x) v) = 0 at hw
    rw [mat_apply, ContinuousLinearEquiv.map_eq_zero_iff] at hw
    refine ⟨v, hw, mt (u.e _).map_eq_zero_iff.mpr hn, (forward_rate_iff u hF hφ x v r).mp ?_⟩
    obtain ⟨s, _, hs, _⟩ := h.rates _ hn
    have hsr : s = r := hs.2.limsup_eq.symm.trans he
    exact hsr ▸ hs

end SmoothDynamics.Frame
