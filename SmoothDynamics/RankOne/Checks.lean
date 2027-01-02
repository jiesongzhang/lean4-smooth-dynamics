/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.NullLines
public import SmoothDynamics.RankOne.Mautner
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# Concrete displacement quotients and tests

Upper triangular matrices test the sign of the shear. Circle inversion
shows the need for the torsion restriction. For compact two-step
homogeneous spaces we construct the maximal projection
directly from the original group and its automorphisms. In arbitrary
nilpotency class we require exponential identities and equivariance,
but no separate choice of an additive lattice of logarithms.
-/

@[expose] public section

namespace SmoothDynamics.RankOne.Checks

/-- Ambient matrix algebra for the Heisenberg example. -/
abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

/-- The three matrix units in the Heisenberg algebra. -/
noncomputable def X : Mat := Matrix.single 0 1 1
noncomputable def Y : Mat := Matrix.single 1 2 1
noncomputable def Z : Mat := Matrix.single 0 2 1

theorem heisenberg_shear (a b : ℝ) :
    (1 + X) * (a • Y + b • Z) * (1 - X) = a • Y + (b + a) • Z := by
  have vanishes (i j k l : Fin 3) (h : j ≠ k) :
      Matrix.single i j (1 : ℝ) * Matrix.single k l (1 : ℝ) = (0 : Mat) :=
    Matrix.single_mul_single_of_ne (1 : ℝ) i j k h 1
  have hxy : X * Y = Z := by simp [X, Y, Z]
  have hxz : X * Z = 0 := vanishes 0 1 0 2 (by decide)
  have hyx : Y * X = 0 := vanishes 1 2 0 1 (by decide)
  have hzx : Z * X = 0 := vanishes 0 2 0 1 (by decide)
  have hl : (1 + X) * (a • Y + b • Z) = a • Y + (b + a) • Z := by
    rw [add_mul, one_mul, mul_add, mul_smul_comm, mul_smul_comm, hxy, hxz,
      smul_zero, add_zero, add_assoc, add_smul]
  rw [hl, mul_sub, mul_one, add_mul, smul_mul_assoc, smul_mul_assoc,
    hyx, hzx, smul_zero, smul_zero, add_zero, sub_zero]

/-- The central line must be invisible to a continuous observation that
is unchanged under conjugation by the first integer shear. -/
theorem heisenberg_central {p : Mat → ℝ} (hc : Continuous p)
    (h : ∀ W : Mat, p ((1 + X) * W * (1 - X)) = p W) : NullLine p Z := by
  apply nullLine_of_shear (y := Y) hc
  intro a b
  rw [← heisenberg_shear, h]

/-- The displacement on the real Lie algebra of circle inversion is onto. -/
theorem inversion_displacement (x : ℝ) : ∃ y : ℝ, -y - y = x :=
  ⟨-x / 2, by ring⟩

/-- Nevertheless the distance from the identity is a continuous
nonconstant invariant of inversion. -/
theorem inversion_invariant :
    ∃ p : UnitAddCircle → ℝ, Continuous p ∧ (∀ x, p (-x) = p x) ∧
      ∃ x, p x ≠ p 0 := by
  refine ⟨fun x : UnitAddCircle ↦ ‖x‖, continuous_norm, norm_neg,
    (↑((1 : ℝ) / 2) : UnitAddCircle), ?_⟩
  change ‖(↑((1 : ℝ) / 2) : AddCircle (1 : ℝ))‖ ≠ ‖(0 : AddCircle (1 : ℝ))‖
  rw [AddCircle.norm_half_period_eq 1, norm_zero]
  norm_num

end SmoothDynamics.RankOne.Checks

namespace SmoothDynamics.RankOne.HomogeneousSpace

/-!
## Specialization to an actual homogeneous space

Mathlib writes the quotient as left cosets. Inversion changes the right
action in the manuscript to left multiplication by the inverse here.
The subgroup need not be normal.
-/

open Function Set Topology

variable {G Γ L : Type*} [Group G] [CommGroup Γ] (Λ : Subgroup G)

/-- Right translations on a homogeneous space in the inverted convention. -/
def translations : RightTranslations G (G ⧸ Λ) where
  act g := MulAction.toPerm g⁻¹
  one x := by rw [MulAction.toPerm_apply, inv_one, one_smul]
  mul g h x := by
    simp only [MulAction.toPerm_apply, mul_inv_rev, mul_smul]

/-- A subgroup-preserving automorphism acts on the space of cosets. -/
def induced (U : MulAut G) (hU : ∀ x, U x ∈ Λ ↔ x ∈ Λ) : Equiv.Perm (G ⧸ Λ) :=
  Quotient.congr (ra := QuotientGroup.leftRel Λ) (rb := QuotientGroup.leftRel Λ)
    U.toEquiv fun x y ↦ by
      rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply]
      change x⁻¹ * y ∈ Λ ↔ (U x)⁻¹ * U y ∈ Λ
      rw [← map_inv, ← map_mul, hU]

theorem induced_mk (U : MulAut G) (hU : ∀ x, U x ∈ Λ ↔ x ∈ Λ) (x : G) :
    induced Λ U hU (QuotientGroup.mk x) = QuotientGroup.mk (U x) := rfl

/-- The induced action on the compact model. -/
def action (U : Γ →* MulAut G) (hU : ∀ g x, U g x ∈ Λ ↔ x ∈ Λ) :
    Γ →* Equiv.Perm (G ⧸ Λ) where
  toFun g := induced Λ (U g) (hU g)
  map_one' := by
    apply Equiv.ext
    intro x
    induction x using QuotientGroup.induction_on with
    | _ y =>
      rw [induced_mk, map_one]
      rfl
  map_mul' g h := by
    apply Equiv.ext
    intro x
    induction x using QuotientGroup.induction_on with
    | _ y =>
      rw [Equiv.Perm.mul_apply, induced_mk, induced_mk, induced_mk, map_mul]
      rfl

theorem covariance (U : Γ →* MulAut G) (hU : ∀ g x, U g x ∈ Λ ↔ x ∈ Λ)
    (g : Γ) (v : G) (x : G ⧸ Λ) :
    (translations Λ).act (U g v) (action Λ U hU g x) =
      action Λ U hU g ((translations Λ).act v x) := by
  induction x using QuotientGroup.induction_on with
  | _ y =>
    change QuotientGroup.mk ((U g v)⁻¹ * U g y) = QuotientGroup.mk (U g (v⁻¹ * y))
    rw [map_mul, map_inv]

variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem hausdorff (hΛ : IsClosed (Λ : Set G)) : T2Space (G ⧸ Λ) := by
  let q := QuotientGroup.mk (s := Λ)
  have hq : IsOpenQuotientMap q := QuotientGroup.isOpenQuotientMap_mk
  rw [t2_iff_isClosed_diagonal,
    ← (hq.prodMap hq).isQuotientMap.isCoinducing.isClosed_preimage]
  have he : Prod.map q q ⁻¹' diagonal (G ⧸ Λ) =
      (fun p : G × G ↦ p.1⁻¹ * p.2) ⁻¹' (Λ : Set G) := by
    ext p
    exact QuotientGroup.eq
  rw [he]
  exact hΛ.preimage (continuous_fst.inv.mul continuous_snd)

variable [TopologicalSpace L] (e : L ≃ₜ G)

theorem orbit_quotient :
    IsQuotientMap (fun x : L ↦ (translations Λ).act (e x) (QuotientGroup.mk 1)) := by
  have he : (fun x : L ↦ (translations Λ).act (e x) (QuotientGroup.mk 1)) =
      QuotientGroup.mk ∘ (Homeomorph.inv G ∘ e) := by
    ext x
    change QuotientGroup.mk ((e x)⁻¹ * 1) = QuotientGroup.mk (e x)⁻¹
    rw [mul_one]
  rw [he]
  exact (QuotientGroup.isQuotientMap_mk Λ).comp
    ((Homeomorph.inv G).isQuotientMap.comp e.isQuotientMap)

theorem joint : Continuous (fun w : L × (G ⧸ Λ) ↦ (translations Λ).act (e w.1) w.2) :=
  (e.continuous.comp continuous_fst).inv.smul continuous_snd

omit [IsTopologicalGroup G] in
theorem continuous_action (U : Γ →* MulAut G) (hc : ∀ g, Continuous (U g : G → G))
    (hU : ∀ g x, U g x ∈ Λ ↔ x ∈ Λ) (g : Γ) :
    Continuous (action Λ U hU g : G ⧸ Λ → G ⧸ Λ) := by
  apply (QuotientGroup.isQuotientMap_mk Λ).continuous_iff.mpr
  exact QuotientGroup.continuous_mk.comp (hc g)

variable [LieRing L] [LieAlgebra ℝ L]

/-- The exponential subgroup of a Lie ideal. -/
def subgroupOfIdeal (D : RightTranslations.ExponentialLaws e)
    (P : RightTranslations.ProductCongruence e) (I : LieIdeal ℝ L) : Subgroup G where
  carrier := e '' (I : Set L)
  one_mem' := ⟨0, I.zero_mem, D.zero⟩
  mul_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    obtain ⟨w, hw, h⟩ := P I x y (I.lie_mem hy)
    exact ⟨x + y + w, I.toSubmodule.add_mem (I.toSubmodule.add_mem hx hy) hw, h.symm⟩
  inv_mem' := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨-x, I.toSubmodule.neg_mem hx, D.inv x⟩

variable (D : RightTranslations.ExponentialLaws e) (P : RightTranslations.ProductCongruence e)
    (I : LieIdeal ℝ L)

omit [IsTopologicalGroup G] in
theorem subgroup_normal : (subgroupOfIdeal e D P I).Normal := by
  constructor
  rintro _ ⟨x, hx, rfl⟩ g
  obtain ⟨u, rfl⟩ := e.surjective g
  obtain ⟨w, hw, h⟩ := P I u x (I.lie_mem hx)
  have hbr : ⁅u + x + w, -u⁆ ∈ I := by
    rw [add_assoc, add_lie, lie_neg, lie_self, neg_zero, zero_add, ← lie_skew]
    exact I.toSubmodule.neg_mem (I.lie_mem (I.toSubmodule.add_mem hx hw))
  obtain ⟨v, hv, hv'⟩ := P I _ _ hbr
  rw [add_assoc u x w, add_comm u, add_neg_cancel_right] at hv'
  exact ⟨x + w + v, I.toSubmodule.add_mem (I.toSubmodule.add_mem hx hw) hv,
    by rw [h, ← D.inv, add_assoc u x w, add_comm u, hv']⟩

/-- The projection onto the cosets of the subgroup generated by the
original lattice and the exponential of the ideal. -/
def projection : G ⧸ Λ → G ⧸ (subgroupOfIdeal e D P I ⊔ Λ) :=
  Subgroup.quotientMapOfLE le_sup_right

omit [IsTopologicalGroup G] in
theorem isQuotientMap_projection : IsQuotientMap (projection Λ e D P I) :=
  (IsQuotientMap.of_comp_iff (QuotientGroup.isQuotientMap_mk Λ)).mp
    (QuotientGroup.isQuotientMap_mk _)

omit [IsTopologicalGroup G] in
theorem sameCoset_iff_projection_eq (x y : G ⧸ Λ) :
    (translations Λ).SameCoset e I x y ↔ projection Λ e D P I x = projection Λ e D P I y := by
  let H := subgroupOfIdeal e D P I
  have hH : H.Normal := subgroup_normal e D P I
  constructor
  · rintro ⟨v, hv, rfl⟩
    induction x using QuotientGroup.induction_on with
    | _ g =>
      change QuotientGroup.mk (s := H ⊔ Λ) g = QuotientGroup.mk ((e v)⁻¹ * g)
      apply QuotientGroup.eq.mpr
      apply (show H ≤ H ⊔ Λ from le_sup_left)
      have h := hH.conj_mem (e v)⁻¹ (H.inv_mem (show e v ∈ H from ⟨v, hv, rfl⟩)) g⁻¹
      rwa [inv_inv, mul_assoc] at h
  · induction x using QuotientGroup.induction_on with
    | _ g =>
      induction y using QuotientGroup.induction_on with
      | _ t =>
        intro h
        change QuotientGroup.mk (s := H ⊔ Λ) g = QuotientGroup.mk t at h
        obtain ⟨n, hn, u, hu, he⟩ := Subgroup.mem_sup_of_normal_left.mp (QuotientGroup.eq.mp h)
        obtain ⟨v, hv, hv'⟩ := H.inv_mem (hH.conj_mem n hn g)
        refine ⟨v, hv, ?_⟩
        change QuotientGroup.mk (s := Λ) ((e v)⁻¹ * g) = QuotientGroup.mk t
        rw [hv', inv_inv, mul_assoc, inv_mul_cancel, mul_one, QuotientGroup.eq,
          mul_inv_rev, mul_assoc, ← he, inv_mul_cancel_left]
        exact hu

/-- The fibers of the explicit projection are path connected. -/
theorem pathConnected_fiber [IsTopologicalAddGroup L] [ContinuousSMul ℝ L]
    (z : G ⧸ (subgroupOfIdeal e D P I ⊔ Λ)) :
    IsPathConnected (projection Λ e D P I ⁻¹' {z}) := by
  obtain ⟨x, rfl⟩ := (isQuotientMap_projection Λ e D P I).surjective z
  have he : projection Λ e D P I ⁻¹' {projection Λ e D P I x} =
      (fun v : L ↦ (translations Λ).act (e v) x) '' (I : Set L) := by
    ext y
    exact eq_comm.trans (sameCoset_iff_projection_eq Λ e D P I x y).symm
  rw [he]
  exact I.toSubmodule.isPathConnected.image
    ((joint Λ e).comp (continuous_id.prodMk continuous_const))

variable (T : RightTranslations.TwoStep e)

omit [IsTopologicalGroup G] in
private theorem square_add (T : RightTranslations.TwoStep e) (x y : L) :
    e (x + y) * e (x + y) = e x * (e y * e y) * e x := by
  have hsym (u v : L) : e u * e v * e u = e (u + v + u) := by
    have h : ⁅u + v + (2 : ℝ)⁻¹ • ⁅u, v⁆, u⁆ = -⁅u, v⁆ := by
      rw [← lie_skew, lie_add, lie_smul, T.central, smul_zero, add_zero,
        lie_add, lie_self, zero_add]
    rw [T.product, T.product, h, smul_neg]
    congr 1
    abel
  rw [T.product (x + y), lie_self, smul_zero, add_zero, T.product y,
    lie_self, smul_zero, add_zero, hsym]
  congr 1
  abel

omit [IsTopologicalGroup G] in
/-- A group automorphism is additive in two-step exponential coordinates.
The symmetric product formula recovers addition from multiplication. -/
def additiveAction (T : RightTranslations.TwoStep e) (U : MulAut G) : L →+ L :=
  AddMonoidHom.mk' (fun x ↦ e.symm (U (e x))) (by
    intro x y
    let f (u : L) := e.symm (U (e u))
    have hf (u : L) : e (f u) = U (e u) := e.apply_symm_apply _
    have h : e (f (x + y)) * e (f (x + y)) = e (f x + f y) * e (f x + f y) := by
      rw [square_add e T (f x), hf, hf, hf, ← map_mul, square_add e T, map_mul, map_mul, map_mul]
    rw [T.product, lie_self, smul_zero, add_zero, T.product, lie_self, smul_zero, add_zero] at h
    apply smul_right_injective L (by norm_num : (2 : ℝ) ≠ 0)
    change (2 : ℝ) • f (x + y) = (2 : ℝ) • (f x + f y)
    rw [two_smul, two_smul]
    exact e.injective h)

variable [ContinuousSMul ℝ L] [T2Space L]
    (U : Γ →* MulAut G) (hc : ∀ g, Continuous (U g : G → G))

/-- The linear action is derived from the continuous automorphisms. -/
noncomputable def linearAction : Γ →* Module.End ℝ L where
  toFun g := ((additiveAction e T (U g)).toRealLinearMap
    (e.symm.continuous.comp ((hc g).comp e.continuous))).toLinearMap
  map_one' := by
    apply LinearMap.ext
    intro v
    change e.symm (U 1 (e v)) = v
    rw [map_one, MulAut.one_apply, e.symm_apply_apply]
  map_mul' g k := by
    apply LinearMap.ext
    intro v
    change e.symm (U (g * k) (e v)) = e.symm (U g (e (e.symm (U k (e v)))))
    rw [map_mul, MulAut.mul_apply, e.apply_symm_apply]

omit [IsTopologicalGroup G] in
theorem exp_linearAction (g : Γ) (v : L) :
    e (linearAction e T U hc g v) = U g (e v) := e.apply_symm_apply _

omit [IsTopologicalGroup G] in
theorem preservesLieBracket : PreservesLieBracket (linearAction e T U hc) := by
  intro g x y
  let A := linearAction e T U hc g
  have he : e (A (x + y + (2 : ℝ)⁻¹ • ⁅x, y⁆)) = e (A x) * e (A y) := by
    dsimp only [A]
    rw [exp_linearAction, ← T.product, map_mul, exp_linearAction, exp_linearAction]
  rw [T.product, map_add A, map_add A, map_smul A] at he
  exact smul_right_injective L (by norm_num : (2 : ℝ)⁻¹ ≠ 0) (add_left_cancel (e.injective he))

variable [Group.FG Γ] [CompactSpace (G ⧸ Λ)] [FiniteDimensional ℝ L]
    [IsTopologicalAddGroup L]

omit [T2Space L] in
/-- For an arbitrary nilpotent group it suffices to specify the
exponential identities, the linear action and a spanning bracket-stable
additive subgroup of the original lattice logarithms. All maps to the
base and the identification of their fibers are then explicit. -/
theorem exists_power_factor_of_lattice [LieModule.IsNilpotent L L]
    (hΛ : IsClosed (Λ : Set G)) (hU : ∀ g x, U g x ∈ Λ ↔ x ∈ Λ)
    (ρ : Γ →* Module.End ℝ L) (he : ∀ g v, e (ρ g v) = U g (e v))
    (S : AddSubgroup L) (hs : Submodule.span ℝ (S : Set L) = ⊤)
    (hb : ∀ x ∈ S, ∀ y ∈ S, ⁅x, y⁆ ∈ S)
    (hl : ∀ x ∈ S, e x ∈ Λ) (hm : ∀ g, MapsTo (ρ g) (S : Set L) S) :
    ∃ m : ℕ, 0 < m ∧ (powMonoidHom (α := Γ) m).range.FiniteIndex ∧
      ∀ K ≤ (powMonoidHom (α := Γ) m).range,
        IsMaximalFactor (action Λ U hU) K (projection Λ e D P (displacementIdeal ρ K)) := by
  have : T2Space (G ⧸ Λ) := hausdorff Λ hΛ
  let x₀ : G ⧸ Λ := QuotientGroup.mk 1
  have h0 (g : Γ) : action Λ U hU g x₀ = x₀ := by
    change QuotientGroup.mk (U g 1) = QuotientGroup.mk (1 : G) (s := Λ)
    rw [map_one]
  have H : LogLattice (translations Λ) e S x₀ := by
    refine ⟨(orbit_quotient Λ e).surjective, ?_, hs, hb⟩
    intro x hx
    change QuotientGroup.mk ((e x)⁻¹ * 1) = QuotientGroup.mk (1 : G) (s := Λ)
    rw [mul_one, QuotientGroup.eq, inv_inv, mul_one]
    exact hl x hx
  have A : ExponentialAction (translations Λ) e ρ (action Λ U hU) := by
    refine ⟨D, joint Λ e, ?_⟩
    intro g v x
    rw [he]
    exact covariance Λ U hU g (e v) x
  obtain ⟨m, hm', hi, ht⟩ := exists_power_noTorsion_baseChange (AlgebraicClosure ℝ) ρ
  refine ⟨m, hm', hi, fun K hK ↦ ⟨isQuotientMap_projection Λ e D P _,
    pathConnected_fiber Λ e D P _, ?_⟩⟩
  intro x y
  exact (A.orbitRelated_iff_sameCoset P H (fun g _ ↦ hm g)
    (fun g hg _ hn _ hz ↦ fixed_of_noTorsion_baseChange (ht g (hK hg)) hn hz)
    (fun g _ ↦ h0 g)).trans (sameCoset_iff_projection_eq Λ e D P _ x y)

/-- The explicit factor for a subgroup of an automorphism action. -/
noncomputable def modelProjection (K : Subgroup Γ) :=
  projection Λ e T.laws T.productCongruence (displacementIdeal (linearAction e T U hc) K)

/-- In a compact two-step homogeneous space the factors for all
subactions are the concrete coset projections, after one finite-index
restriction. The induced linear action, period lattice, closed fibers and
quotient topology are all obtained from the group law and compactness. -/
theorem exists_power_projection (hΛ : IsClosed (Λ : Set G))
    (hU : ∀ g x, U g x ∈ Λ ↔ x ∈ Λ) :
    ∃ m : ℕ, 0 < m ∧ (powMonoidHom (α := Γ) m).range.FiniteIndex ∧
      ∀ K ≤ (powMonoidHom (α := Γ) m).range,
        IsMaximalFactor (action Λ U hU) K (modelProjection Λ e T U hc K) := by
  have : LieModule.IsNilpotent L L := T.nilpotent
  have h0 (g : Γ) : action Λ U hU g (QuotientGroup.mk 1) = QuotientGroup.mk 1 := by
    change QuotientGroup.mk (U g 1) = QuotientGroup.mk (1 : G) (s := Λ)
    rw [map_one]
  have he (g : Γ) (y : L) (x : G ⧸ Λ) :
      (translations Λ).act (e (linearAction e T U hc g y)) (action Λ U hU g x) =
        action Λ U hU g ((translations Λ).act (e y) x) := by
    rw [exp_linearAction]
    exact covariance Λ U hU g (e y) x
  have H := T.logLattice (orbit_quotient Λ e)
  apply exists_power_factor_of_lattice Λ e T.laws T.productCongruence U hΛ hU
    (linearAction e T U hc) (exp_linearAction e T U hc) _ H.spans H.bracket _
    (T.maps_lattice (preservesLieBracket e T U hc) h0 he)
  intro x hx
  have h := H.fixes x hx
  change QuotientGroup.mk ((e x)⁻¹ * 1) = QuotientGroup.mk (1 : G) (s := Λ) at h
  rwa [mul_one, QuotientGroup.eq, inv_inv, mul_one] at h

/-- The explicit model factor is compact Hausdorff with path-connected
fibers. It carries a unique equivariant quotient action and is universal
for all continuous invariant maps to arbitrary Hausdorff spaces. -/
theorem exists_power_maximal (hΛ : IsClosed (Λ : Set G))
    (hU : ∀ g x, U g x ∈ Λ ↔ x ∈ Λ) :
    ∃ m : ℕ, 0 < m ∧ (powMonoidHom (α := Γ) m).range.FiniteIndex ∧
      ∀ K ≤ (powMonoidHom (α := Γ) m).range,
        let Y := G ⧸ (subgroupOfIdeal e T.laws T.productCongruence
          (displacementIdeal (linearAction e T U hc) K) ⊔ Λ)
        let q : G ⧸ Λ → Y := modelProjection Λ e T U hc K
        IsQuotientMap q ∧ CompactSpace Y ∧ T2Space Y ∧
        (∀ y, IsPathConnected (q ⁻¹' {y})) ∧
        (∀ k ∈ K, ∀ x, q (action Λ U hU k x) = q x) ∧
        (∃! b : (Γ ⧸ K) →* (Y ≃ₜ Y), ∀ g : Γ, ∀ x, b g (q x) = q (action Λ U hU g x)) ∧
        ∀ (Z : Type*) [TopologicalSpace Z] [T2Space Z] (f : G ⧸ Λ → Z),
          Continuous f → (∀ k ∈ K, ∀ x, f (action Λ U hU k x) = f x) →
          ∃! g, Continuous g ∧ g ∘ q = f := by
  obtain ⟨m, hm, hi, h⟩ := exists_power_projection Λ e T U hc hΛ hU
  refine ⟨m, hm, hi, ?_⟩
  intro K hK
  have H := h K hK
  exact ⟨H.quotient, H.quotient.surjective.compactSpace H.quotient.continuous,
    H.hausdorff, H.connected, H.invariant, H.quotient_action (continuous_action Λ U hc hU),
    fun _ _ _ _ hf hi ↦ H.factor hf hi⟩

end SmoothDynamics.RankOne.HomogeneousSpace

/-! ## Periods in arbitrary nilpotency class -/

namespace SmoothDynamics.RankOne.HomogeneousSpace

open Function Set Topology Filter
open scoped Topology

variable {G L : Type*} [Group G] [TopologicalSpace G] [LieRing L] [LieAlgebra ℝ L]
    [TopologicalSpace L] (e : L ≃ₜ G)
    (D : RightTranslations.ExponentialLaws e) (P : RightTranslations.ProductCongruence e)

private abbrev deeper (I : LieIdeal ℝ L) : LieIdeal ℝ L := ⁅(⊤ : LieIdeal ℝ L), I⁆

omit [TopologicalSpace L] in
private theorem bracket_deeper (I : LieIdeal ℝ L) (x : L) {y : L} (hy : y ∈ I) :
    ⁅x, y⁆ ∈ deeper I := LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) hy

private theorem mem_subgroup_iff (I : LieIdeal ℝ L) (x : L) :
    e x ∈ subgroupOfIdeal e D P I ↔ x ∈ I := by
  constructor
  · rintro ⟨y, hy, he⟩
    rwa [← e.injective he]
  · exact fun hx ↦ ⟨x, hx, rfl⟩

private theorem congruent_iff (I : LieIdeal ℝ L) (x y : L) :
    QuotientGroup.mk (s := subgroupOfIdeal e D P I) (e x) = QuotientGroup.mk (e y) ↔
      x - y ∈ I := by
  rw [eq_comm, QuotientGroup.eq]
  constructor
  · rintro ⟨v, hv, he⟩
    obtain ⟨w, hw, h⟩ := P I y v (I.lie_mem hv)
    rw [he, mul_inv_cancel_left] at h
    rw [e.injective h, add_assoc, add_sub_cancel_left]
    exact I.toSubmodule.add_mem hv hw
  · intro h
    obtain ⟨v, hv, he⟩ := D.add I y _ h
    rw [add_sub_cancel] at he
    exact ⟨v, hv, by rw [he, inv_mul_cancel_left]⟩

noncomputable def logCommutator (x y : L) : L :=
  e.symm (e x * e y * (e x)⁻¹ * (e y)⁻¹)

omit [LieRing L] [LieAlgebra ℝ L] in
private theorem exp_logCommutator (x y : L) :
    e (logCommutator e x y) = e x * e y * (e x)⁻¹ * (e y)⁻¹ := e.apply_symm_apply _

include D P in
private theorem logCommutator_approx (I : LieIdeal ℝ L) (x y : L) (h : ⁅x, y⁆ ∈ I) :
    logCommutator e x y - ⁅x, y⁆ ∈ deeper I := by
  let J := deeper I
  let H := subgroupOfIdeal e D P J
  have : H.Normal := subgroup_normal e D P J
  let q := QuotientGroup.mk' H
  obtain ⟨v, hv, he⟩ := D.shear J x y (bracket_deeper I x h)
  obtain ⟨w, hw, hprod⟩ := P J (y + ⁅x, y⁆) (-y) (by
    rw [lie_neg, add_lie, lie_self, zero_add, lie_skew]
    exact bracket_deeper I y h)
  rw [add_comm y, add_neg_cancel_right, D.inv] at hprod
  have hv' : q (e v) = 1 := (QuotientGroup.eq_one_iff _).mpr
    ((mem_subgroup_iff e D P J v).mpr hv)
  have hw' : q (e (⁅x, y⁆ + w)) = q (e ⁅x, y⁆) :=
    (congruent_iff e D P J _ _).mpr (by rw [add_sub_cancel_left]; exact hw)
  rw [← hprod, add_comm ⁅x, y⁆ y, he, D.inv, map_mul, map_mul q _ (e v), hv', mul_one] at hw'
  apply (congruent_iff e D P J _ _).mp
  change q (e (logCommutator e x y)) = q (e ⁅x, y⁆)
  rw [exp_logCommutator, map_mul]
  exact hw'

include D P in
private theorem bracket_mem_of_logCommutator_mem [LieModule.IsNilpotent L L]
    (I : LieIdeal ℝ L) (x y : L) (h : logCommutator e x y ∈ I) : ⁅x, y⁆ ∈ I := by
  obtain ⟨N, hN⟩ := LieModule.IsNilpotent.nilpotent ℝ L L
  have hmem (n : ℕ) : ⁅x, y⁆ ∈ I ⊔ LieModule.lowerCentralSeries ℝ L L n := by
    induction n with
    | zero => exact (show (⊤ : LieIdeal ℝ L) ≤ I ⊔ ⊤ from le_sup_right) (LieSubmodule.mem_top _)
    | succ n ih =>
      have h' := logCommutator_approx e D P _ x y ih
      unfold deeper at h'
      rw [LieSubmodule.lie_sup, ← LieModule.lowerCentralSeries_succ] at h'
      have hle := sup_le_sup_right (LieSubmodule.lie_le_right I ⊤)
        (LieModule.lowerCentralSeries ℝ L L (n + 1))
      have hm := (I ⊔ LieModule.lowerCentralSeries ℝ L L (n + 1)).toSubmodule.sub_mem
        ((show I ≤ I ⊔ LieModule.lowerCentralSeries ℝ L L (n + 1) from le_sup_left) h) (hle h')
      rwa [sub_sub_cancel] at hm
  have hn := hmem N
  rwa [hN, sup_bot_eq] at hn

variable (Λ : Subgroup G)

private abbrev periodSpan (I : LieIdeal ℝ L) :=
  Submodule.span ℝ {x | e x ∈ Λ ∧ x ∈ I}

private def SpansLayer (I : LieIdeal ℝ L) : Prop :=
  I.toSubmodule ≤ periodSpan e Λ I ⊔ (deeper I).toSubmodule

private theorem periodSpan_le (I : LieIdeal ℝ L) : periodSpan e Λ I ≤ I.toSubmodule :=
  Submodule.span_le.mpr fun _ h ↦ h.2

omit [TopologicalSpace L] in
private theorem bracket_derived (I : LieIdeal ℝ L) (x y : L)
    (hx : x ∈ deeper (⊤ : LieIdeal ℝ L)) (hy : y ∈ I) : ⁅x, y⁆ ∈ deeper (deeper I) := by
  change x ∈ (deeper (⊤ : LieIdeal ℝ L)).toSubmodule at hx
  unfold deeper at hx
  rw [LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx
  let W : LieIdeal ℝ L := deeper (deeper I)
  induction hx using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨a, _, b, _, rfl⟩ := hu
    rw [lie_lie]
    exact W.toSubmodule.sub_mem (bracket_deeper _ _ (bracket_deeper I b hy))
      (bracket_deeper _ _ (bracket_deeper I a hy))
  | zero => rw [zero_lie]; exact W.zero_mem
  | add u v _ _ hu hv => rw [add_lie]; exact W.toSubmodule.add_mem hu hv
  | smul a u _ hu => rw [smul_lie]; exact W.toSubmodule.smul_mem a hu

include D P in
private theorem spans_deeper (hs : SpansLayer e Λ ⊤) (I : LieIdeal ℝ L)
    (hi : SpansLayer e Λ I) : SpansLayer e Λ (deeper I) := by
  let J := deeper I
  let W := periodSpan e Λ J ⊔ (deeper J).toSubmodule
  have hbr (x y : L) (hx : x ∈ periodSpan e Λ ⊤) (hy : y ∈ periodSpan e Λ I) :
      ⁅x, y⁆ ∈ W := by
    apply lie_mem_of_span _ hx hy
    intro u hu v hv
    have hb := bracket_deeper I u hv.2
    have h := logCommutator_approx e D P J u v hb
    have hj : logCommutator e u v ∈ J :=
      (J.toSubmodule.sub_mem_iff_left hb).mp ((LieSubmodule.lie_le_right _ _) h)
    have hp : e (logCommutator e u v) ∈ Λ := by
      rw [exp_logCommutator]
      exact Λ.mul_mem (Λ.mul_mem (Λ.mul_mem hu.1 hv.1) (Λ.inv_mem hu.1)) (Λ.inv_mem hv.1)
    have h₁ : logCommutator e u v ∈ W :=
      Submodule.mem_sup_left (Submodule.subset_span ⟨hp, hj⟩)
    have h₂ := W.sub_mem h₁ (Submodule.mem_sup_right h)
    rwa [sub_sub_cancel] at h₂
  unfold SpansLayer
  change J.toSubmodule ≤ W
  unfold J deeper
  rw [LieSubmodule.lieIdeal_oper_eq_linear_span']
  apply Submodule.span_le.mpr
  rintro _ ⟨x, hx, y, hy, rfl⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (hs hx)
  have hby := bracket_derived I b y hb hy
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp (hi hy)
  rw [add_lie, lie_add]
  exact W.add_mem ((W.add_mem (hbr a u ha hu)) (Submodule.mem_sup_right
    (bracket_deeper J a hv))) (Submodule.mem_sup_right hby)

variable [CompactSpace (G ⧸ Λ)]
    [FiniteDimensional ℝ L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L]

include D P in
private theorem spans_top : SpansLayer e Λ ⊤ := by
  let W := periodSpan e Λ ⊤ ⊔ (deeper (⊤ : LieIdeal ℝ L)).toSubmodule
  suffices W = ⊤ from this.ge
  by_contra h
  obtain ⟨f, hf, hw⟩ := Submodule.exists_le_ker_of_lt_top W (lt_top_iff_ne_top.mpr h)
  have hq := (QuotientGroup.isQuotientMap_mk Λ).comp e.isQuotientMap
  have heq (x y : L) (hxy : QuotientGroup.mk (e x) = QuotientGroup.mk (s := Λ) (e y)) :
      f x = f y := by
    obtain ⟨w, hw', he⟩ := P _ (-x) y (bracket_deeper ⊤ _ (LieSubmodule.mem_top _))
    rw [D.inv] at he
    have hper : e (-x + y + w) ∈ Λ := he ▸ QuotientGroup.eq.mp hxy
    have hm : -x + y + w ∈ W := Submodule.mem_sup_left
      (Submodule.subset_span ⟨hper, LieSubmodule.mem_top _⟩)
    have hu := (W.add_mem_iff_left (Submodule.mem_sup_right hw')).mp hm
    have hz := LinearMap.mem_ker.mp (hw hu)
    rwa [map_add, map_neg, neg_add_eq_zero] at hz
  obtain ⟨g, ⟨hg, hgf⟩, _⟩ :=
    existsUnique_continuous_descend hq f.continuous_of_finiteDimensional heq
  have ho : Surjective g := by
    intro t
    obtain ⟨v, rfl⟩ := LinearMap.surjective_iff_ne_zero.mpr hf t
    exact ⟨_, congrFun hgf v⟩
  have hb := (isCompact_range hg).bddAbove
  rw [Set.range_eq_univ.mpr ho] at hb
  exact not_bddAbove_univ hb

variable [LieModule.IsNilpotent L L]

omit [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L]
    [T2Space L] [FiniteDimensional ℝ L] in
private theorem exists_lcs_bot (I : LieIdeal ℝ L) : ∃ N : ℕ, LieSubmodule.lcs N I = ⊥ := by
  obtain ⟨N, hbot⟩ := LieModule.IsNilpotent.nilpotent ℝ L L
  change LieSubmodule.lcs N (⊤ : LieIdeal ℝ L) = ⊥ at hbot
  have h := LieSubmodule.lcs_sup (N₁ := I) (N₂ := ⊤) (k := N)
  rw [sup_top_eq, hbot, sup_bot_eq] at h
  exact ⟨N, h.symm⟩

include D P in
private theorem periodSpan_eq (I : LieIdeal ℝ L) (hi : SpansLayer e Λ I) :
    periodSpan e Λ I = I.toSubmodule := by
  have h (n : ℕ) : SpansLayer e Λ (LieSubmodule.lcs n I) := by
    induction n with
    | zero => exact hi
    | succ n ih =>
      rw [LieSubmodule.lcs_succ]
      exact spans_deeper e D P Λ (spans_top e D P Λ) _ ih
  obtain ⟨N, hN⟩ := exists_lcs_bot I
  refine le_antisymm (periodSpan_le e Λ I) ?_
  suffices ∀ n ≤ N, (LieSubmodule.lcs n I).toSubmodule ≤ periodSpan e Λ I from
    this 0 (Nat.zero_le N)
  intro n hn
  induction hn using Nat.decreasingInduction with
  | self =>
    rw [hN]
    exact bot_le
  | of_succ n _ ih =>
    rw [LieSubmodule.lcs_succ] at ih
    apply le_trans (h n)
    refine sup_le (Submodule.span_mono ?_) ih
    exact fun x hx ↦ ⟨hx.1, LieSubmodule.lcs_le_self n I hx.2⟩

include D P in
/-- Cocompactness forces the logarithms of the subgroup to span the
whole Lie algebra. The subgroup need not be discrete. -/
theorem span_logarithms : Submodule.span ℝ {x | e x ∈ Λ} = ⊤ := by
  have h := periodSpan_eq e D P Λ ⊤ (spans_top e D P Λ)
  simp only [periodSpan, LieSubmodule.mem_top, and_true] at h
  exact h

include D P in
/-- Cocompactness supplies logarithms spanning each lower central layer. -/
theorem span_lower_logarithms (n : ℕ) :
    Submodule.span ℝ {x | e x ∈ Λ ∧ x ∈ LieSubmodule.lcs n (⊤ : LieIdeal ℝ L)} =
      (LieSubmodule.lcs n (⊤ : LieIdeal ℝ L)).toSubmodule := by
  apply periodSpan_eq e D P Λ
  induction n with
  | zero => exact spans_top e D P Λ
  | succ n ih =>
    rw [LieSubmodule.lcs_succ]
    exact spans_deeper e D P Λ (spans_top e D P Λ) _ ih

variable {Γ : Type*} [CommGroup Γ] (ρ : Γ →* Module.End ℝ L)
    (hρ : ∀ g x, e x ∈ Λ → e (ρ g x) ∈ Λ)

include D P hρ in
private theorem spans_displacement (K : Subgroup Γ) :
    SpansLayer e Λ (displacementIdeal ρ K) := by
  let I := displacementIdeal ρ K
  let J := deeper I
  let W := periodSpan e Λ I ⊔ J.toSubmodule
  have hle : W ≤ I.toSubmodule :=
    sup_le (periodSpan_le _ _ _) (LieSubmodule.lie_le_right _ _)
  let A : LieIdeal ℝ L :=
    { W with lie_mem := fun {x y} hy ↦ Submodule.mem_sup_right (bracket_deeper I x (hle hy)) }
  change displacementIdeal ρ K ≤ A
  apply displacementIdeal_le_iff.mpr
  intro g hg x
  have h : Submodule.span ℝ {v | e v ∈ Λ} ≤ W.comap (ρ g - 1) := by
    apply Submodule.span_le.mpr
    intro v hv
    have hd : ρ g v - v ∈ I := sub_mem_displacementIdeal hg v
    have hb := bracket_deeper I (-v) hd
    rw [lie_sub, neg_lie v v, lie_self, neg_zero, sub_zero] at hb
    obtain ⟨z, hz, he⟩ := P J (-v) (ρ g v) hb
    rw [D.inv, add_comm (-v), ← sub_eq_add_neg] at he
    have hp : e (ρ g v - v + z) ∈ Λ := he ▸ Λ.mul_mem (Λ.inv_mem hv) (hρ g v hv)
    have hw : ρ g v - v + z ∈ W := Submodule.mem_sup_left (Submodule.subset_span
      ⟨hp, I.toSubmodule.add_mem hd ((LieSubmodule.lie_le_right _ _) hz)⟩)
    exact (W.add_mem_iff_left (Submodule.mem_sup_right hz)).mp hw
  rw [span_logarithms e D P Λ] at h
  exact h Submodule.mem_top

include D P hρ in
/-- The displacement ideal is spanned by logarithms of subgroup elements
inside it, even if all logarithms together are not an additive subgroup. -/
theorem span_displacement_logarithms (K : Subgroup Γ) :
    Submodule.span ℝ {x | e x ∈ Λ ∧ x ∈ displacementIdeal ρ K} =
      (displacementIdeal ρ K).toSubmodule :=
  periodSpan_eq e D P Λ _ (spans_displacement e D P Λ ρ hρ K)

omit [CompactSpace (G ⧸ Λ)] [FiniteDimensional ℝ L] [IsTopologicalAddGroup L]
    [ContinuousSMul ℝ L] [T2Space L] [LieModule.IsNilpotent L L] in
include D P in
theorem exp_zsmul (v : L) (n : ℤ) : e (n • v) = (e v) ^ n := by
  have h (m : ℕ) : e (m • v) = (e v) ^ m := by
    induction m with
    | zero => rw [zero_smul, D.zero, pow_zero]
    | succ m ih =>
      have hb : ⁅m • v, v⁆ = 0 := by
        rw [← Nat.cast_smul_eq_nsmul ℝ, smul_lie, lie_self, smul_zero]
      obtain ⟨w, hw, he⟩ := P ⊥ _ _ ((LieSubmodule.mem_bot _).mpr hb)
      rw [(LieSubmodule.mem_bot _).mp hw, add_zero] at he
      rw [succ_nsmul, pow_succ, ← ih, he]
  cases n with
  | ofNat m =>
    change e ((m : ℤ) • v) = (e v) ^ (m : ℤ)
    rw [natCast_zsmul, zpow_natCast, h]
  | negSucc m =>
    rw [Int.negSucc_eq, neg_smul, D.inv, zpow_neg, ← Nat.cast_succ, natCast_zsmul,
      zpow_natCast, h]

variable [IsTopologicalGroup G] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] [FiniteDimensional ℝ E]

include D P in
/-- The projection of all logarithms to a quotient without null lines is
discrete. A small group commutator lies one level deeper. -/
theorem finite_projected_logarithms (I : LieIdeal ℝ L) (π : L →ₗ[ℝ] E)
    (hr : Surjective π) (hker : ∀ x : L, π x = 0 ↔ x ∈ I)
    (p : E → ℝ) (hc : Continuous p) (hz : ∀ z, NullLine p z → z = 0)
    (hp : ∀ x : L, e x ∈ Λ → (∀ y : L, ⁅y, x⁆ ∈ I) → p (π x) = p 0)
    (B : ℝ) : {y ∈ π '' {x | e x ∈ Λ} | ‖y‖ ≤ B}.Finite := by
  obtain ⟨s, he⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hr)
  have hsec (z : E) : π (s z) = z := LinearMap.congr_fun he z
  let H := subgroupOfIdeal e D P I
  have : H.Normal := subgroup_normal e D P I
  let q := QuotientGroup.mk' H
  have heq (x y : L) : π x = π y ↔ q (e x) = q (e y) := by
    rw [← sub_eq_zero, ← map_sub, hker]
    exact (congruent_iff e D P I x y).symm
  have hs (x : L) : q (e (s (π x))) = q (e x) := (heq _ _).mp (hsec _)
  have hs' := s.continuous_of_finiteDimensional
  have hπ := π.continuous_of_finiteDimensional
  obtain ⟨t, ht, _, hspan, _⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℝ {x | e x ∈ Λ}
  have ht' := hspan.trans (span_logarithms e D P Λ)
  obtain ⟨N, hN⟩ := LieModule.IsNilpotent.nilpotent ℝ L L
  have hseq (j : ℕ) (hj : j ≤ N) (x : ℕ → L) (hx : ∀ n, e (x n) ∈ Λ)
      (hmem : ∀ n, x n ∈ LieModule.lowerCentralSeries ℝ L L j)
      (hl : Tendsto (fun n ↦ π (x n)) atTop (𝓝 0)) :
      ∀ᶠ n in atTop, π (x n) = 0 := by
    induction hj using Nat.decreasingInduction generalizing x with
    | self =>
      apply Eventually.of_forall
      intro n
      have h := hmem n
      rw [hN, LieSubmodule.mem_bot] at h
      rw [h, map_zero]
    | of_succ j _ ih =>
      have hall : ∀ᶠ n in atTop, ∀ y ∈ t, ⁅y, x n⁆ ∈ I := by
        apply (eventually_all_finset t).mpr
        intro y hy
        have h₁ (n : ℕ) : e (logCommutator e y (x n)) ∈ Λ := by
          rw [exp_logCommutator]
          exact Λ.mul_mem (Λ.mul_mem (Λ.mul_mem (ht hy) (hx n)) (Λ.inv_mem (ht hy)))
            (Λ.inv_mem (hx n))
        have h₂ (n : ℕ) : logCommutator e y (x n) ∈ LieModule.lowerCentralSeries ℝ L L (j + 1) :=
          by
            let J := LieModule.lowerCentralSeries ℝ L L (j + 1)
            have hb : ⁅y, x n⁆ ∈ J := by
              unfold J
              rw [LieModule.lowerCentralSeries_succ]
              exact bracket_deeper _ y (hmem n)
            exact (J.toSubmodule.sub_mem_iff_left hb).mp
              ((LieSubmodule.lie_le_right _ _) (logCommutator_approx e D P J y _ hb))
        have h₃ : Tendsto (fun n ↦ π (logCommutator e y (x n))) atTop (𝓝 0) := by
          let f (z : E) := π (logCommutator e y (s z))
          have hfc : Continuous f :=
            hπ.comp (e.symm.continuous.comp
              (((continuous_const.mul (e.continuous.comp hs')).mul continuous_const).mul
                (e.continuous.comp hs').inv))
          have hf0 : f 0 = 0 := by
            dsimp only [f, logCommutator]
            rw [map_zero, D.zero, mul_one, mul_inv_cancel, inv_one, mul_one, ← D.zero,
              e.symm_apply_apply, map_zero]
          have hf : Tendsto (f ∘ (fun n ↦ π (x n))) atTop (𝓝 0) :=
            hf0 ▸ (hfc.tendsto _).comp hl
          apply hf.congr
          intro n
          apply (heq _ _).mpr
          simp only [exp_logCommutator, map_mul, map_inv, hs]
        filter_upwards [ih _ h₁ h₂ h₃] with n hn
        exact bracket_mem_of_logCommutator_mem e D P I y _ ((hker _).mp hn)
      apply eventually_zero_of_integer_multiples hc hz hl
      filter_upwards [hall] with n hn
      intro m
      rw [← map_zsmul]
      apply hp
      · rw [exp_zsmul e D P]
        exact Λ.zpow_mem (hx n) m
      intro y
      have hright : ⁅x n, y⁆ ∈ I := by
        have h : Submodule.span ℝ (t : Set L) ≤
            I.toSubmodule.comap (LieModule.toEnd ℝ L L (x n)) := by
          apply Submodule.span_le.mpr
          intro z hz'
          change ⁅x n, z⁆ ∈ I
          rw [← lie_skew]
          exact I.toSubmodule.neg_mem (hn z hz')
        rw [ht'] at h
        exact h Submodule.mem_top
      rw [← Int.cast_smul_eq_zsmul ℝ, lie_smul, ← lie_skew]
      exact I.toSubmodule.smul_mem _ (I.toSubmodule.neg_mem hright)
  by_contra hi
  let u := Set.Infinite.natEmbedding _ hi
  let y (n : ℕ) : E := u n
  have hy (n : ℕ) : y n ∈ Metric.closedBall (0 : E) B := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (u n).property.2
  obtain ⟨z, _, v, hv, hl⟩ := (isCompact_closedBall (0 : E) B).tendsto_subseq hy
  choose x hx he' using fun n ↦ (u (v n)).property.1
  have hx' (n : ℕ) : e (x n) ∈ Λ := hx n
  have hel : Tendsto (fun n ↦ π (x n)) atTop (𝓝 z) := hl.congr fun n ↦ (he' n).symm
  let d (n : ℕ) := e.symm ((e (x n))⁻¹ * e (x (n + 1)))
  have hd (n : ℕ) : e (d n) ∈ Λ := by
    dsimp only [d]
    rw [e.apply_symm_apply]
    exact Λ.mul_mem (Λ.inv_mem (hx' n)) (hx' _)
  have hdlim : Tendsto (fun n ↦ π (d n)) atTop (𝓝 0) := by
    have htend := (e.continuous.comp hs').tendsto z |>.comp hel
    have ht' := (hπ.comp e.symm.continuous).tendsto _ |>.comp
      (htend.inv.mul (htend.comp (tendsto_add_atTop_nat 1)))
    rw [inv_mul_cancel, Function.comp_apply, ← D.zero, e.symm_apply_apply, map_zero] at ht'
    apply ht'.congr
    intro n
    apply (heq _ _).mpr
    dsimp only [Function.comp_apply, d]
    rw [e.apply_symm_apply, e.apply_symm_apply, map_mul, map_inv, hs, hs, map_mul, map_inv]
  obtain ⟨n, hn⟩ := (hseq 0 (Nat.zero_le _) d hd (fun _ ↦ LieSubmodule.mem_top _) hdlim).exists
  have h : π (x n) = π (x (n + 1)) := by
    apply (heq _ _).mpr
    rw [← inv_mul_eq_one, ← map_inv, ← map_mul]
    have h' := (heq _ _).mp (hn.trans (map_zero π).symm)
    dsimp only [d] at h'
    rwa [e.apply_symm_apply, D.zero, map_one] at h'
  exact Nat.succ_ne_self n (hv.injective (u.injective
    (Subtype.ext ((he' _).symm.trans (h.symm.trans (he' _))))))

omit [IsTopologicalGroup G] in
include D P in
private theorem log_compact_layers (I : LieIdeal ℝ L) (hi : SpansLayer e Λ I) :
    RightTranslations.CompactLayers {x | e x ∈ Λ} I := by
  intro n
  let J := LieSubmodule.lcs n I
  let B := deeper J
  let S := AddSubgroup.closure {x | e x ∈ Λ ∧ x ∈ J}
  have hl (r : ℕ) : SpansLayer e Λ (LieSubmodule.lcs r I) := by
    induction r with
    | zero => exact hi
    | succ r ih =>
      rw [LieSubmodule.lcs_succ]
      exact spans_deeper e D P Λ (spans_top e D P Λ) _ ih
  have hs : Submodule.span ℝ {x ∈ S | x ∈ J} = J.toSubmodule := by
    refine le_antisymm (Submodule.span_le.mpr (fun _ h ↦ h.2)) ?_
    apply le_trans (periodSpan_eq e D P Λ J (hl n)).ge
    exact Submodule.span_mono (fun _ h ↦ ⟨AddSubgroup.subset_closure h, h.2⟩)
  obtain ⟨C, hc, hC, hr⟩ := compact_additive_representatives S J.toSubmodule hs
  refine ⟨C, hc, hC, ?_⟩
  intro v hv
  obtain ⟨u, hu, c, hc', rfl⟩ := hr v hv
  have hrepl (a : L) (ha : a ∈ S) :
      ∃ b : L, e b ∈ Λ ∧ b ∈ J ∧ ∃ z ∈ B, b + z = a := by
    induction ha using AddSubgroup.closure_induction with
    | mem x hx => exact ⟨x, hx.1, hx.2, 0, B.zero_mem, add_zero x⟩
    | zero => exact ⟨0, by rw [D.zero]; exact Λ.one_mem, J.zero_mem, 0, B.zero_mem, add_zero _⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, hj, z, hz, rfl⟩ := hx
      obtain ⟨b, hb, hj', w, hw, rfl⟩ := hy
      obtain ⟨t, ht, he⟩ := P B a b (bracket_deeper J _ hj')
      refine ⟨a + b + t, he ▸ Λ.mul_mem ha hb, J.toSubmodule.add_mem
        (J.toSubmodule.add_mem hj hj') ((LieSubmodule.lie_le_right _ _) ht),
        z + w - t, B.toSubmodule.sub_mem (B.toSubmodule.add_mem hz hw) ht, ?_⟩
      abel
    | neg x _ hx =>
      obtain ⟨a, ha, hj, z, hz, rfl⟩ := hx
      exact ⟨-a, by rw [D.inv]; exact Λ.inv_mem ha, J.toSubmodule.neg_mem hj,
        -z, B.toSubmodule.neg_mem hz, by abel⟩
  obtain ⟨a, ha, _, z, hz, rfl⟩ := hrepl u hu
  exact ⟨a, ha, c, hc', z, hz, by abel⟩

variable (U : Γ →* MulAut G) (hU : ∀ g x, U g x ∈ Λ ↔ x ∈ Λ)
    (he : ∀ g v, e (ρ g v) = U g (e v))

include D P he in
private theorem invariant_logarithms (K : Subgroup Γ)
    (hf : ∀ k ∈ K, ∀ n : ℕ, 0 < n → ∀ z : L, (ρ k ^ n) z = z → ρ k z = z)
    (f : G ⧸ Λ → ℝ) (hc : Continuous f) (hi : ∀ k : K, ∀ x, f (action Λ U hU k x) = f x)
    (v : L) (hv : v ∈ displacementIdeal ρ K) : e v ∈ (translations Λ).stabilizer f := by
  let R := translations Λ
  let x₀ : G ⧸ Λ := QuotientGroup.mk 1
  have d := D.translations (joint Λ e) hc
  obtain ⟨I, hz, ha⟩ := exists_nullLine_ideal d.displacement_continuous
    (D.add_invariance d) (D.shear_invariance d)
  have hI : ∀ w ∈ I, e w ∈ R.stabilizer f := by
    apply (RightTranslations.nullIdeal_iff_stabilizer d I).mp
    intro w hw
    simpa only [one_smul] using (hz w).mp hw 1
  have hperiod (w : L) (hw : e w ∈ Λ) (h : ∀ y : L, ⁅y, w⁆ ∈ I) :
      d.displacement w = d.displacement 0 := by
    rw [(d.displacement_zero_iff 0).mpr d.zero, d.displacement_zero_iff]
    apply RightTranslations.mem_stabilizer.mp
    apply D.central_period I hI x₀ (orbit_quotient Λ e).surjective w _ h
    change QuotientGroup.mk ((e (-w))⁻¹ * 1) = QuotientGroup.mk (1 : G) (s := Λ)
    rw [mul_one, QuotientGroup.eq, inv_inv, mul_one, D.inv]
    exact Λ.inv_mem hw
  have hle : displacementIdeal ρ K ≤ I := by
    apply displacementIdeal_le_iff.mpr
    intro k hk
    have ht : ∀ y, d.displacement (ρ k y) = d.displacement y := by
      apply d.displacement_invariant _ (action Λ U hU k) (hi ⟨k, hk⟩)
      intro y x
      rw [he]
      exact congrArg f (covariance Λ U hU k (e y) x)
    have hm : MapsTo (ρ k) {x | e x ∈ Λ} {x | e x ∈ Λ} := by
      intro x hx
      change e (ρ k x) ∈ Λ
      rw [he]
      exact (hU _ _).mpr hx
    let c := (Module.finBasis ℝ (L ⧸ I.toSubmodule)).equivFun
    let π := c.toLinearMap.comp I.toSubmodule.mkQ
    have hker (x : L) : π x = 0 ↔ x ∈ I := by
      change c (I.toSubmodule.mkQ x) = 0 ↔ x ∈ I
      rw [map_eq_zero_iff _ c.injective, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      rfl
    have hr := c.surjective.comp I.toSubmodule.mkQ_surjective
    exact displacement_mem_of_finite_projection _ (span_logarithms e D P Λ) I
      d.displacement_continuous hz ha hperiod (ρ k) ht
      ((Module.End.isUnit_iff _).mp ((Group.isUnit k).map ρ)).2 hm (hf k hk)
      π hr hker (finite_projected_logarithms e D P Λ I π hr hker)
  exact hI v (hle hv)

include D P he in
/-- In arbitrary nilpotency class, compactness and the exponential
identities suffice to construct the maximal factor. The lattice
logarithms need not be supplied as a bracket-stable additive set. -/
theorem maximal_factor (hΛ : IsClosed (Λ : Set G)) (K : Subgroup Γ)
    (hf : ∀ k ∈ K, ∀ n : ℕ, 0 < n → ∀ z : L, (ρ k ^ n) z = z → ρ k z = z) :
    IsMaximalFactor (action Λ U hU) K (projection Λ e D P (displacementIdeal ρ K)) := by
  have : T2Space (G ⧸ Λ) := hausdorff Λ hΛ
  let R := translations Λ
  let x₀ : G ⧸ Λ := QuotientGroup.mk 1
  have hS (g : Γ) (x : L) (hx : e x ∈ Λ) : e (ρ g x) ∈ Λ := by
    rw [he]
    exact (hU _ _).mpr hx
  have hfix (x : L) (hx : e x ∈ Λ) : R.act (e x) x₀ = x₀ := by
    change QuotientGroup.mk ((e x)⁻¹ * 1) = QuotientGroup.mk (1 : G) (s := Λ)
    rwa [mul_one, QuotientGroup.eq, inv_inv, mul_one]
  have ho : ∀ x, ∃ v, R.act (e v) x₀ = x := (orbit_quotient Λ e).surjective
  have hi := log_compact_layers e D P Λ _ (spans_displacement e D P Λ ρ hS K)
  have ht := log_compact_layers e D P Λ ⊤ (spans_top e D P Λ)
  have hc := D.isCompact_cosets_of_layers P (joint Λ e) _ ht hi ho hfix
  refine ⟨isQuotientMap_projection Λ e D P _, pathConnected_fiber Λ e D P _, ?_⟩
  intro x y
  rw [← sameCoset_iff_projection_eq]
  constructor
  · intro h
    apply h _ (D.coset_equivalence P R _) hc.isClosed
    intro k u
    obtain ⟨z, rfl⟩ := ho u
    obtain ⟨w, hw, hw'⟩ := D.add _ z _ (sub_mem_displacementIdeal k.property z (ρ := ρ))
    rw [add_sub_cancel, he] at hw'
    have h0 : action Λ U hU k x₀ = x₀ := by
      change QuotientGroup.mk (U k 1) = QuotientGroup.mk (1 : G) (s := Λ)
      rw [map_one]
    refine ⟨w, hw, ?_⟩
    have hcov := covariance Λ U hU k (e z) x₀
    rw [h0, hw', R.mul] at hcov
    exact hcov
  · rintro ⟨v, hv, rfl⟩
    apply orbitRelated_iff_real.mpr
    intro f hf' hi'
    exact (RightTranslations.mem_stabilizer.mp
      (invariant_logarithms e D P Λ ρ U hU he K hf f hf' hi' v hv) x).symm

include D P he in
/-- One finite-index restriction works simultaneously for all subgroups. -/
theorem exists_power_factor [Group.FG Γ] (hΛ : IsClosed (Λ : Set G)) :
    ∃ m : ℕ, 0 < m ∧ (powMonoidHom (α := Γ) m).range.FiniteIndex ∧
      ∀ K ≤ (powMonoidHom (α := Γ) m).range,
        IsMaximalFactor (action Λ U hU) K (projection Λ e D P (displacementIdeal ρ K)) := by
  obtain ⟨m, hm, hi, ht⟩ := exists_power_noTorsion_baseChange (AlgebraicClosure ℝ) ρ
  refine ⟨m, hm, hi, fun K hK ↦ maximal_factor e D P Λ ρ U hU he hΛ K ?_⟩
  exact fun g hg _ hn _ hz ↦ fixed_of_noTorsion_baseChange (ht g (hK hg)) hn hz

end SmoothDynamics.RankOne.HomogeneousSpace
