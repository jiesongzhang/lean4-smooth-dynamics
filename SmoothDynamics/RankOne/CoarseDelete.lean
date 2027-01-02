/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarseEndpoint
public import SmoothDynamics.RankOne.CoarseComplement

/-!
# Delete one endpoint and split the parent tangent

We use redundant parameters in the original stable space. The new
parent is obtained by composing its predecessor k with the retraction
onto the zero fiber of v = Rᵢ ∘ k. Its derivative is Dk − Dv. No
choices of bases of the varying kernels or images are needed.
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped ContDiff

namespace SmoothDynamics.RankOne.Coarse

variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℕ → X → E → E} {N i : ℕ} {v k : X → E → E} {d : Set X}

/-- The tangent projection of a centered retraction. -/
noncomputable def lin (v : X → E → E) (x : X) : E →L[ℝ] E :=
  fderiv ℝ (v x) 0

theorem Germ.lin_comp (hv : Germ v) (hk : Germ k) (x : X) (z : E) :
    lin (fun y ↦ v y ∘ k y) x z = lin v x (lin k x z) := by
  have hd : HasFDerivAt (v x) (lin v x) (k x 0) := by rw [hk.zero]; exact hv.derivative x
  exact DFunLike.congr_fun (hd.comp 0 (hk.derivative x)).fderiv z

/-- A smooth family retracting onto the single slope in the original
stable coordinates. It gives a smooth parametrization of that plaque,
with redundant coordinates. -/
structure Block (R : ℕ → X → E → E) (i : ℕ) (v : X → E → E) : Prop where
  germ : Germ v
  retract : ∀ᶠ z in 𝓝 (0 : E), ∀ x, R i x (v x z) = v x z ∧ (R i x z = z → v x z = z)

theorem Block.idempotent (V : Block R i v) :
    ∀ᶠ z in 𝓝 (0 : E), ∀ x, v x (v x z) = v x z := by
  filter_upwards [V.retract, V.germ.small V.retract] with z hz hsmall
  exact fun x ↦ (hsmall x x).2 (hz x).1

theorem Block.linear_projection (V : Block R i v) (x : X) (z : E) :
    lin v x (lin v x z) = lin v x z :=
  derivative_projection (V.germ.zero x) (V.germ.derivative x)
    (V.idempotent.mono fun _ hz ↦ hz x) z

theorem Endpoints.block (A : Endpoints R N) (hi : i < N)
    (hk : Germ k) (hr : Parent R i k) (hv : Germ (fun x ↦ R i x ∘ k x)) :
    Block R i (fun x ↦ R i x ∘ k x) := by
  refine ⟨hv, ?_⟩
  filter_upwards [hr, A.image, hk.small A.image] with z hz h₁ h₂
  intro x
  refine ⟨(h₂ x x i hi).2, fun h ↦ ?_⟩
  have ht := (h₁ x i hi).1
  rw [h] at ht
  rw [comp_apply, (hz x).2 ht, h]

/-- The new projection factors through the parent tangent and has
image there. Both equalities follow from identities of germs. -/
theorem Endpoints.factors (A : Endpoints R N) (hi : i < N)
    (hk : Germ k) (hr : Parent R i k) (hv : Germ (fun x ↦ R i x ∘ k x)) :
    let v := fun x ↦ R i x ∘ k x
    ∀ x z, lin k x (lin v x z) = lin v x z ∧ lin v x (lin k x z) = lin v x z := by
  intro v x z
  have hleft : k x ∘ v x =ᶠ[𝓝 (0 : E)] v x := by
    filter_upwards [hk.small A.image, hv.small hr] with w hw hw'
    exact (hw' x x).2 (hw x x i hi).1
  have hright : v x ∘ k x =ᶠ[𝓝 (0 : E)] v x := by
    filter_upwards [hr, hk.small hr] with w hw hw'
    exact congrArg (R i x) ((hw' x x).2 (hw x).1)
  rw [← hk.lin_comp hv, ← hv.lin_comp hk]
  exact ⟨DFunLike.congr_fun hleft.fderiv_eq z, DFunLike.congr_fun hright.fderiv_eq z⟩

/-- One induction step, including the tangent identities used in
telescoping the splitting. -/
theorem Endpoints.delete [FiniteDimensional ℝ E] (A : Endpoints R N)
    (hd : Dense d) (S : Returns R N d) (hi : i < N)
    (hwall : ∀ x : d, Wall R i x.val) (hk : Germ k) (hr : Parent R i k) :
    ∃ v k' : X → E → E, Block R i v ∧ Germ k' ∧ Parent R (i + 1) k' ∧
      (∀ x z, lin k x (lin v x z) = lin v x z ∧ lin v x (lin k x z) = lin v x z) ∧
      (∀ x z, lin k' x z = lin k x z - lin v x z) := by
  let v := fun x ↦ R i x ∘ k x
  have hv : Germ v := S.endpoint hd hi (A.holder i hi) hk hr hwall
  have V := A.block hi hk hr hv
  have hfactor := A.factors hi hk hr hv
  obtain ⟨l, hl, hlD, he⟩ := hv.complement V.idempotent
  refine ⟨v, _, V, hk.comp hl, ?_, hfactor, ?_⟩
  · unfold Parent
    filter_upwards [he, hr, hl.small hr] with z hz hrz ht
    intro x
    constructor
    · intro j hj
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hji
      · exact (hz x).1
      · exact (ht x x).1 j hji
    · intro h
      have hkz := (hrz x).2 (fun j hj ↦ h j (Nat.lt_succ_of_lt hj))
      have hvz : v x z = 0 := by
        change R i x (k x z) = 0
        rw [hkz]
        exact h i (Nat.lt_succ_self i)
      rw [comp_apply, (hz x).2 hvz, hkz]
  · intro x z
    have hD : lin l x = ContinuousLinearMap.id ℝ E - lin v x := hlD x
    rw [hk.lin_comp hl, hD, sub_apply, ContinuousLinearMap.id_apply, map_sub,
      (hfactor x z).1]


end SmoothDynamics.RankOne.Coarse
