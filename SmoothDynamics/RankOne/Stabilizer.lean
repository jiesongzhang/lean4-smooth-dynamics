/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.Observable
public import SmoothDynamics.RankOne.Descent
public import SmoothDynamics.RankOne.Displacement
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-!
# Removing the normal kernel of an observable

A right action is written in the order of the right translations on a
left lattice quotient. Passing from an exponential in the quotient to
a representative in the original group only requires equality after
applying the quotient homomorphism.
-/

@[expose] public section

namespace SmoothDynamics.RankOne

/-- Right translations, including their action order. -/
structure RightTranslations (G X : Type*) [Group G] where
  act : G → Equiv.Perm X
  one : ∀ x, act 1 x = x
  mul : ∀ a b x, act (a * b) x = act b (act a x)

namespace RightTranslations

variable {X G Q : Type*} [Group G] [Group Q]
variable (R : RightTranslations G X)

/-- All right translations fixing the observable. -/
def stabilizer (φ : X → ℝ) : Subgroup G where
  carrier := {a | ∀ x, φ (R.act a x) = φ x}
  one_mem' := fun x ↦ congrArg φ (R.one x)
  mul_mem' := by
    intro a b ha hb x
    rw [R.mul, hb (R.act a x), ha x]
  inv_mem' := by
    intro a ha x
    have h : φ (R.act a (R.act a⁻¹ x)) = φ (R.act a⁻¹ x) := ha _
    rw [← R.mul, inv_mul_cancel, R.one] at h
    exact h.symm

variable {R} {φ : X → ℝ} {q : G →* Q}

/-- Membership means that every observation is unchanged by the translation. -/
theorem mem_stabilizer {a : G} :
    a ∈ R.stabilizer φ ↔ ∀ x, φ (R.act a x) = φ x := Iff.rfl

/-- Two lifts of the same quotient element act identically on the
observable. They need not induce the same map of the total space. -/
theorem observe_eq (h : q.ker ≤ R.stabilizer φ) {a b : G} (ha : q a = q b) (x : X) :
    φ (R.act a x) = φ (R.act b x) := by
  have hk : b⁻¹ * a ∈ q.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, ha, inv_mul_cancel]
  have ht := mem_stabilizer.mp (h hk) (R.act b x)
  rwa [← R.mul, ← mul_assoc, mul_inv_cancel, one_mul] at ht

/-- Every lift of a central element fixing the observable belongs to the
normal core of the stabilizer. -/
theorem central_mem_core (h : q.ker ≤ R.stabilizer φ) {a : G}
    (ha : a ∈ R.stabilizer φ) (hc : ∀ b, q b * q a = q a * q b) :
    a ∈ (R.stabilizer φ).normalCore := by
  intro b
  apply mem_stabilizer.mpr
  intro x
  have he : q (b * a * b⁻¹) = q a := by
    rw [map_mul, map_mul, map_inv, hc, mul_assoc, mul_inv_cancel, mul_one]
  exact (observe_eq h he x).trans (mem_stabilizer.mp ha x)

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- Algebraic input from the exponential of the quotient group. The
representative can be chosen by any linear section before exponentiating.
The shear identity is the conjugation formula when the second bracket
vanishes. The last condition says that the quotient has removed the Lie
algebra of the normal core. -/
structure QuotientExponential (R : RightTranslations G X) (φ : X → ℝ)
    (q : G →* Q) (s : L → G) : Prop where
  kernel : q.ker ≤ R.stabilizer φ
  zero : q (s 0) = 1
  shear : ∀ z y : L, ⁅z, ⁅z, y⁆⁆ = 0 → q (s (y + ⁅z, y⁆)) = q (s z * s y * s (-z))
  central : ∀ z : L, (∀ y : L, ⁅z, y⁆ = 0) →
    ∀ (t : ℝ) (b : G), q b * q (s (t • z)) = q (s (t • z)) * q b
  faithful : ∀ z : L, (∀ t : ℝ, s (t • z) ∈ (R.stabilizer φ).normalCore) → z = 0

namespace QuotientExponential

variable {s : L → G}

/-- The absence of central null lines follows from the definition of
the normal core and faithfulness of the quotient on lines. -/
theorem center_zero (D : QuotientExponential R φ q s)
    (z : L) (hz : ∀ t : ℝ, ∀ x, φ (R.act (s (t • z)) x) = φ x)
    (hc : ∀ y : L, ⁅z, y⁆ = 0) : z = 0 :=
  D.faithful z fun t ↦
    central_mem_core D.kernel (mem_stabilizer.mpr (hz t)) (D.central z hc t)

/-- A symmetry induces the covariance of the observable on the quotient
even when it does not preserve the section. -/
theorem covariance (D : QuotientExponential R φ q s) (U : G ≃* G) (g : Equiv.Perm X)
    (h : ∀ a x, g (R.act a x) = R.act (U a) (g x)) (T : Module.End ℝ L)
    (ht : ∀ y, q (s (T y)) = q (U (s y))) (y : L) (x : X) :
    φ (R.act (s (T y)) (g x)) = φ (g (R.act (s y) x)) := by
  rw [h]
  exact observe_eq D.kernel (ht y) (g x)

variable [TopologicalSpace L] [TopologicalSpace X]

/-- Lift the quotient identities to the differences of a continuous
observable on the total space. -/
theorem translations (D : QuotientExponential R φ q s)
    (hr : Continuous (fun w : L × X ↦ R.act (s w.1) w.2)) (hp : Continuous φ) :
    TranslationData (fun z ↦ R.act (s z)) φ where
  zero x := by
    have hv : s 0 ∈ q.ker := MonoidHom.mem_ker.mpr D.zero
    exact mem_stabilizer.mp (D.kernel hv) x
  continuous := (hp.comp hr).sub (hp.comp continuous_snd)
  conjugate z y hy x := by
    have he := observe_eq D.kernel (D.shear z y hy) x
    rw [R.mul, R.mul] at he
    exact he

end QuotientExponential

/-!
## An intrinsic version using the original exponential

Both identities below concern arbitrary Lie ideals and are independent of the
observable. They express equality of two exponential coordinates modulo an ideal
and the adjoint formula when the second bracket vanishes modulo that ideal.
For two-step groups they follow directly from the multiplication law.
-/

/-- Exponential identities modulo Lie ideals, written using representatives. -/
structure ExponentialLaws (expG : L → G) : Prop where
  zero : expG 0 = 1
  add : ∀ I : LieIdeal ℝ L, ∀ y z : L, z ∈ I →
    ∃ w ∈ I, expG (y + z) = expG y * expG w
  shear : ∀ I : LieIdeal ℝ L, ∀ z y : L, ⁅z, ⁅z, y⁆⁆ ∈ I →
    ∃ w ∈ I, expG (y + ⁅z, y⁆) = expG z * expG y * expG (-z) * expG w

variable {expG : L → G}

/-- For a Lie algebra of nilpotency class at most two, the exponential
coordinates require only the truncated product formula. -/
theorem ExponentialLaws.of_twoStep
    (hc : ∀ x y z : L, ⁅x, ⁅y, z⁆⁆ = 0)
    (hm : ∀ x y : L, expG x * expG y = expG (x + y + (2 : ℝ)⁻¹ • ⁅x, y⁆)) :
    ExponentialLaws expG := by
  have hzero : expG 0 = 1 := by
    apply mul_left_cancel (a := expG 0)
    rw [hm, mul_one, zero_add, lie_zero, smul_zero, zero_add]
  refine ⟨hzero, ?_, ?_⟩
  · intro I y z hz
    refine ⟨z - (2 : ℝ)⁻¹ • ⁅y, z⁆, I.toSubmodule.sub_mem hz
      (I.toSubmodule.smul_mem _ (I.lie_mem hz)), ?_⟩
    rw [hm, lie_sub, lie_smul, hc, smul_zero, sub_zero, add_assoc, sub_add_cancel]
  · intro I z y _
    refine ⟨0, I.zero_mem, ?_⟩
    have hbr : ⁅z + y + (2 : ℝ)⁻¹ • ⁅z, y⁆, -z⁆ = ⁅z, y⁆ := by
      rw [lie_neg, ← lie_skew, neg_neg, lie_add, lie_smul, hc, smul_zero,
        add_zero, lie_add, lie_self, zero_add]
    rw [hzero, mul_one, hm, hm, hbr]
    congr 1
    have hh : (2 : ℝ)⁻¹ • ⁅z, y⁆ + (2 : ℝ)⁻¹ • ⁅z, y⁆ = ⁅z, y⁆ := by
      rw [← add_smul, show (2 : ℝ)⁻¹ + 2⁻¹ = 1 by norm_num, one_smul]
    calc
      y + ⁅z, y⁆ = y + ((2 : ℝ)⁻¹ • ⁅z, y⁆ + (2 : ℝ)⁻¹ • ⁅z, y⁆) := congrArg (y + ·) hh.symm
      _ = _ := by abel

/-- The law at the zero ideal is the exact conjugation identity. -/
theorem ExponentialLaws.conjugate (D : ExponentialLaws expG) {z y : L}
    (h : ⁅z, ⁅z, y⁆⁆ = 0) : expG (y + ⁅z, y⁆) = expG z * expG y * expG (-z) := by
  obtain ⟨w, hw, he⟩ := D.shear ⊥ z y ((LieSubmodule.mem_bot _).mpr h)
  rwa [((LieSubmodule.mem_bot _).mp hw), D.zero, mul_one] at he

/-- If a period at one point becomes central modulo an invisible ideal,
its translation preserves the observable at every point. -/
theorem ExponentialLaws.central_period (D : ExponentialLaws expG)
    (I : LieIdeal ℝ L) (hi : ∀ v ∈ I, expG v ∈ R.stabilizer φ)
    (x₀ : X) (ho : ∀ x, ∃ y, R.act (expG y) x₀ = x)
    (v : L) (hfix : R.act (expG (-v)) x₀ = x₀)
    (hc : ∀ y : L, ⁅y, v⁆ ∈ I) : expG v ∈ R.stabilizer φ := by
  apply mem_stabilizer.mpr
  intro x
  obtain ⟨y, rfl⟩ := ho x
  have hb : ⁅-v, y⁆ ∈ I := by rw [neg_lie, lie_skew]; exact hc y
  obtain ⟨a, ha, he⟩ := D.shear I (-v) y (I.lie_mem hb)
  obtain ⟨b, hb', he'⟩ := D.add I y _ hb
  calc
    φ (R.act (expG v) (R.act (expG y) x₀)) = φ (R.act (expG (y + ⁅-v, y⁆)) x₀) := by
      rw [he, R.mul, mem_stabilizer.mp (hi a ha), R.mul, R.mul, hfix, neg_neg]
    _ = φ (R.act (expG y) x₀) := by rw [he', R.mul, mem_stabilizer.mp (hi b hb')]

variable [TopologicalSpace X] [TopologicalSpace L]

/-- The original exponential, with no choice of a quotient section. -/
theorem ExponentialLaws.translations (D : ExponentialLaws expG)
    (hr : Continuous (fun w : L × X ↦ R.act (expG w.1) w.2)) (hp : Continuous φ) :
    TranslationData (fun z ↦ R.act (expG z)) φ where
  zero x := by rw [D.zero, R.one]
  continuous := (hp.comp hr).sub (hp.comp continuous_snd)
  conjugate z y hy x := by rw [D.conjugate hy, R.mul, R.mul]

variable [CompactSpace X]

/-- Null ideals are exactly the ideals whose exponential translations
preserve the observable. -/
theorem nullIdeal_iff_stabilizer (d : TranslationData (fun z ↦ R.act (expG z)) φ)
    (I : LieIdeal ℝ L) :
    NullIdeal d.displacement I ↔ ∀ z ∈ I, expG z ∈ R.stabilizer φ := by
  have h0 : d.displacement 0 = 0 := (d.displacement_zero_iff 0).mpr d.zero
  simp only [NullIdeal, h0, TranslationData.displacement_zero_iff, mem_stabilizer]

/-- Preservation by the ideal implies constancy of displacement on its cosets. -/
theorem ExponentialLaws.add_invariance (D : ExponentialLaws expG)
    (d : TranslationData (fun z ↦ R.act (expG z)) φ)
    (I : LieIdeal ℝ L) (hi : NullIdeal d.displacement I)
    (y z : L) (hz : z ∈ I) : d.displacement (y + z) = d.displacement y := by
  obtain ⟨w, hw, he⟩ := D.add I y z hz
  have hfix := mem_stabilizer.mp ((nullIdeal_iff_stabilizer d I).mp hi w hw)
  unfold TranslationData.displacement
  congr 1
  apply ContinuousMap.ext
  intro x
  change φ (R.act (expG (y + z)) x) - φ x = φ (R.act (expG y) x) - φ x
  rw [he, R.mul, hfix]

/-- Conjugation by an invisible line acts as a shear on vectors whose
second bracket lies in an invisible ideal. -/
theorem ExponentialLaws.shear_invariance (D : ExponentialLaws expG)
    (d : TranslationData (fun z ↦ R.act (expG z)) φ)
    (I : LieIdeal ℝ L) (hi : NullIdeal d.displacement I)
    (z : L) (hz : NullLine d.displacement z) (y : L) (hy : ⁅z, ⁅z, y⁆⁆ ∈ I) :
    d.displacement (y + ⁅z, y⁆) = d.displacement y := by
  obtain ⟨w, hw, he⟩ := D.shear I z y hy
  have hfix := mem_stabilizer.mp ((nullIdeal_iff_stabilizer d I).mp hi w hw)
  have hp : ∀ x, φ (R.act (expG z) x) = φ x := by
    simpa only [one_smul] using (d.null_iff z).mp hz 1
  have hm : ∀ x, φ (R.act (expG (-z)) x) = φ x := by
    simpa only [neg_one_smul] using (d.null_iff z).mp hz (-1)
  symm
  unfold TranslationData.displacement
  refine norm_eq_of_reindex _ _ (R.act (expG z)) ?_
  intro x
  change φ (R.act (expG y) (R.act (expG z) x)) - φ (R.act (expG z) x) =
    φ (R.act (expG (y + ⁅z, y⁆)) x) - φ x
  rw [he, R.mul, hfix, R.mul, R.mul, hp, hm]

variable [FiniteDimensional ℝ L] [LieModule.IsNilpotent L L]
    [IsTopologicalAddGroup L] [ContinuousSMul ℝ L]

/-- Construct the Lie ideal of all one-parameter subgroups in the observable
stabilizer. A symmetry has no nontrivial Jordan chains at one modulo this ideal. -/
theorem ExponentialLaws.stabilizer_ideal (D : ExponentialLaws expG)
    (hr : Continuous (fun w : L × X ↦ R.act (expG w.1) w.2)) (hp : Continuous φ) :
    ∃ I : LieIdeal ℝ L,
      (∀ z : L, z ∈ I ↔ ∀ t : ℝ, expG (t • z) ∈ R.stabilizer φ) ∧
      ∀ (T : Module.End ℝ L) (g : Equiv.Perm X), (∀ x, φ (g x) = φ x) →
        (∀ y x, R.act (expG (T y)) (g x) = g (R.act (expG y) x)) →
        ∀ n : ℕ, ∀ x : L, ((T - 1) ^ n) x ∈ I → T x - x ∈ I := by
  have d := D.translations hr hp
  obtain ⟨I, hi, ha⟩ := exists_nullLine_ideal d.displacement_continuous
    (D.add_invariance d) (D.shear_invariance d)
  refine ⟨I, fun z ↦ (hi z).trans (d.null_iff z), ?_⟩
  intro T g hg ht
  exact displacement_mem_nullIdeal d.displacement_continuous hi ha T
    (d.displacement_invariant T g hg (fun y x ↦ congrArg φ (ht y x)))

end RightTranslations

namespace RightTranslations

/-!
## Building a lattice of periods for two-step groups

The set of periods need not itself be additive in exponential coordinates.
The periods whose half brackets with all periods are periods do form an
additive subgroup. It contains twice every period.
-/

variable {X G L : Type*} [Group G] [LieRing L] [LieAlgebra ℝ L]

/-- The two-step group law in exponential coordinates. -/
structure TwoStep (expG : L → G) : Prop where
  central : ∀ x y z : L, ⁅x, ⁅y, z⁆⁆ = 0
  product : ∀ x y : L, expG x * expG y = expG (x + y + (2 : ℝ)⁻¹ • ⁅x, y⁆)

/-- The logarithms of elements fixing a chosen origin. -/
def periods (R : RightTranslations G X) (expG : L → G) (x₀ : X) : Set L :=
  {v | R.act (expG v) x₀ = x₀}

namespace TwoStep

variable {R : RightTranslations G X} {x₀ : X} {expG : L → G} {x y : L}

theorem laws (T : TwoStep expG) : ExponentialLaws expG :=
  ExponentialLaws.of_twoStep T.central T.product

theorem nilpotent (T : TwoStep expG) : LieModule.IsNilpotent L L := by
  apply LieModule.IsNilpotent.mk (R := ℝ) (k := 2) L
  rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_succ,
    LieModule.lowerCentralSeries_zero, LieSubmodule.lie_eq_bot_iff]
  have h : ⁅(⊤ : LieIdeal ℝ L), (⊤ : LieIdeal ℝ L)⁆ ≤ LieAlgebra.center ℝ L := by
    apply (LieSubmodule.lie_le_iff _ _ _).mpr
    exact fun y _ z _ t ↦ T.central t y z
  exact fun t _ _ hz ↦ h hz t

theorem zero_mem (T : TwoStep expG) (R : RightTranslations G X) (x₀ : X) :
    (0 : L) ∈ R.periods expG x₀ := by
  change R.act (expG 0) x₀ = x₀
  rw [T.laws.zero, R.one]

theorem neg_mem (T : TwoStep expG) (hx : x ∈ R.periods expG x₀) :
    -x ∈ R.periods expG x₀ := by
  change R.act (expG x) x₀ = x₀ at hx
  change R.act (expG (-x)) x₀ = x₀
  calc
    _ = R.act (expG x * expG (-x)) x₀ := by rw [R.mul, hx]
    _ = x₀ := by rw [T.product, lie_neg, lie_self, neg_zero, smul_zero, add_zero,
      add_neg_cancel, T.laws.zero, R.one]

theorem bracket_mem (T : TwoStep expG) (hx : x ∈ R.periods expG x₀)
    (hy : y ∈ R.periods expG x₀) : ⁅x, y⁆ ∈ R.periods expG x₀ := by
  have he : expG (y + ⁅x, y⁆) * expG (-y) = expG ⁅x, y⁆ := by
    rw [T.product, lie_neg, add_lie, lie_self, ← lie_skew ⁅x, y⁆, T.central,
      neg_zero, zero_add, neg_zero, smul_zero, add_zero, add_comm y, add_neg_cancel_right]
  change R.act (expG ⁅x, y⁆) x₀ = x₀
  rw [← he, T.laws.conjugate (T.central x x y), R.mul, R.mul, R.mul]
  have hn : R.act (expG (-x)) x₀ = x₀ := T.neg_mem hx
  rw [show R.act (expG x) x₀ = x₀ from hx, show R.act (expG y) x₀ = x₀ from hy, hn]
  exact T.neg_mem hy

theorem add_mem (T : TwoStep expG) (hx : x ∈ R.periods expG x₀)
    (hy : y ∈ R.periods expG x₀) (hxy : (2 : ℝ)⁻¹ • ⁅x, y⁆ ∈ R.periods expG x₀) :
    x + y ∈ R.periods expG x₀ := by
  let z := (2 : ℝ)⁻¹ • ⁅x, y⁆
  have he : expG (x + y) * expG z = expG x * expG y := by
    dsimp only [z]
    rw [T.product, T.product x y, lie_smul, T.central, smul_zero, smul_zero, add_zero]
  change R.act (expG (x + y)) x₀ = x₀
  apply (R.act (expG z)).injective
  rw [← R.mul, he, R.mul, show R.act (expG x) x₀ = x₀ from hx,
    show R.act (expG y) x₀ = x₀ from hy]
  exact Eq.symm hxy

/-- The additive subgroup of periods with integral half brackets. -/
def lattice (T : TwoStep expG) (R : RightTranslations G X) (x₀ : X) : AddSubgroup L where
  carrier := {v | v ∈ R.periods expG x₀ ∧
    ∀ w ∈ R.periods expG x₀, (2 : ℝ)⁻¹ • ⁅v, w⁆ ∈ R.periods expG x₀}
  zero_mem' := ⟨T.zero_mem R x₀, fun w _ ↦ by rw [zero_lie, smul_zero]; exact T.zero_mem R x₀⟩
  add_mem' := by
    intro u v hu hv
    refine ⟨T.add_mem hu.1 hv.1 (hu.2 _ hv.1), ?_⟩
    intro w hw
    rw [add_lie, smul_add]
    apply T.add_mem (hu.2 _ hw) (hv.2 _ hw)
    rw [lie_smul, T.central, smul_zero, smul_zero]
    exact T.zero_mem R x₀
  neg_mem' := by
    intro u hu
    refine ⟨T.neg_mem hu.1, ?_⟩
    intro w hw
    rw [neg_lie, smul_neg]
    exact T.neg_mem (hu.2 w hw)

theorem double_mem (T : TwoStep expG) (hx : x ∈ R.periods expG x₀) :
    (2 : ℝ) • x ∈ T.lattice R x₀ := by
  constructor
  · rw [two_smul]
    apply T.add_mem hx hx
    rw [lie_self, smul_zero]
    exact T.zero_mem R x₀
  · intro y hy
    rw [smul_lie, inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]
    exact T.bracket_mem hx hy

theorem bracket_mem_lattice (T : TwoStep expG)
    (hx : x ∈ T.lattice R x₀) (hy : y ∈ T.lattice R x₀) : ⁅x, y⁆ ∈ T.lattice R x₀ := by
  have h := T.double_mem (hx.2 y hy.1)
  rwa [smul_inv_smul₀ (by norm_num : (2 : ℝ) ≠ 0)] at h

variable [TopologicalSpace X] [CompactSpace X] [FiniteDimensional ℝ L]
    [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L]

/-- Compactness forces the additive lattice of periods to span. A missing
direction in the abelianization would give a continuous real-valued
surjection from a compact space. Centrality of brackets then recovers
every missing bracket from periods. -/
theorem lattice_spans (T : TwoStep expG)
    (hq : Topology.IsQuotientMap (fun x : L ↦ R.act (expG x) x₀)) :
    Submodule.span ℝ (T.lattice R x₀ : Set L) = ⊤ := by
  let W := Submodule.span ℝ (T.lattice R x₀ : Set L)
  let Z : LieIdeal ℝ L := ⁅(⊤ : LieIdeal ℝ L), (⊤ : LieIdeal ℝ L)⁆
  have hz : Z ≤ LieAlgebra.center ℝ L := by
    apply (LieSubmodule.lie_le_iff _ _ _).mpr
    exact fun y _ z _ t ↦ T.central t y z
  have he : W ⊔ Z.toSubmodule = ⊤ := by
    by_contra h
    obtain ⟨f, hf, hker⟩ :=
      Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr h)
    have hw (v : L) (hv : v ∈ R.periods expG x₀) : f v = 0 := by
      apply LinearMap.mem_ker.mp
      apply hker
      apply Submodule.mem_sup_left
      have hmem := W.smul_mem (2 : ℝ)⁻¹ (Submodule.subset_span (T.double_mem hv))
      rwa [inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)] at hmem
    have heq (u v : L) (huv : R.act (expG u) x₀ = R.act (expG v) x₀) : f u = f v := by
      have hmem : u + -v + (2 : ℝ)⁻¹ • ⁅u, -v⁆ ∈ R.periods expG x₀ := by
        change R.act (expG _) x₀ = x₀
        rw [← T.product, R.mul, huv, ← R.mul, T.product, lie_neg, lie_self, neg_zero,
          smul_zero, add_zero, add_neg_cancel, T.laws.zero, R.one]
      have hbr : f ⁅u, -v⁆ = 0 := LinearMap.mem_ker.mp
        (hker (Submodule.mem_sup_right
          (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top u) (LieSubmodule.mem_top (-v)))))
      have h := hw _ hmem
      rwa [map_add, map_smul, hbr, smul_zero, add_zero, map_add, map_neg,
        ← sub_eq_add_neg, sub_eq_zero] at h
    obtain ⟨g, ⟨hg, hgf⟩, _⟩ := existsUnique_continuous_descend hq
      f.continuous_of_finiteDimensional heq
    have ho : Function.Surjective g := by
      intro t
      obtain ⟨v, rfl⟩ := LinearMap.surjective_iff_ne_zero.mpr hf t
      exact ⟨_, congrFun hgf v⟩
    have hb := (isCompact_range hg).bddAbove
    rw [Set.range_eq_univ.mpr ho] at hb
    exact not_bddAbove_univ hb
  have hbr (a b : L) : ⁅a, b⁆ ∈ W := by
    have hmem (v : L) : v ∈ W ⊔ Z.toSubmodule := he.symm ▸ Submodule.mem_top
    obtain ⟨u, hu, s, hs, rfl⟩ := Submodule.mem_sup.mp (hmem a)
    obtain ⟨v, hv, t, ht, rfl⟩ := Submodule.mem_sup.mp (hmem b)
    have hs' : ⁅s, v + t⁆ = 0 := by rw [← lie_skew, hz hs (v + t), neg_zero]
    rw [add_lie, hs', add_zero, lie_add, hz ht u, add_zero]
    exact lie_mem_of_span (fun _ ha _ hb ↦
      Submodule.subset_span (T.bracket_mem_lattice ha hb)) hu hv
  have hle : Z.toSubmodule ≤ W := by
    let U : LieIdeal ℝ L := { W with lie_mem := fun {_ _} _ ↦ hbr _ _ }
    have hzu : Z ≤ U := (LieSubmodule.lie_le_iff _ _ _).mpr fun a _ b _ ↦ hbr a b
    exact hzu
  rwa [sup_eq_left.mpr hle] at he

end TwoStep

end RightTranslations

/-!
## Compactness of rational orbits

Induction up the lower central series gives compactness of orbits
through the origin, then compactness of the entire coset relation
by the diagonal action. No quotient Lie group is needed.
-/

open scoped Pointwise

/-- A compact set of additive representatives for a subspace spanned
by its vectors in an additive subgroup. -/
theorem compact_additive_representatives {L : Type*} [AddCommGroup L] [Module ℝ L]
    [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L]
    [FiniteDimensional ℝ L] (S : AddSubgroup L)
    (W : Submodule ℝ L) (hs : Submodule.span ℝ {x ∈ S | x ∈ W} = W) :
    ∃ C : Set L, IsCompact C ∧ C ⊆ W ∧
      ∀ x ∈ W, ∃ y ∈ S, ∃ z ∈ C, y + z = x := by
  obtain ⟨t, ht, _, ht', _⟩ :=
    Submodule.exists_finset_span_eq_linearIndepOn ℝ {x ∈ S | x ∈ W}
  have h (s : Set L) (hfin : s.Finite) (hsub : s ⊆ {x ∈ S | x ∈ W}) :
      ∃ C : Set L, IsCompact C ∧ C ⊆ W ∧
        ∀ x ∈ Submodule.span ℝ s, ∃ y ∈ S, ∃ z ∈ C, y + z = x := by
    induction s, hfin using Set.Finite.induction_on with
    | empty =>
      refine ⟨{0}, isCompact_singleton, Set.singleton_subset_iff.mpr W.zero_mem, ?_⟩
      intro x hx
      rw [Submodule.span_empty, Submodule.mem_bot] at hx
      exact ⟨0, S.zero_mem, 0, rfl, (zero_add _).trans hx.symm⟩
    | @insert u s _ _ ih =>
      obtain ⟨hu, hw⟩ := hsub (Set.mem_insert u s)
      obtain ⟨C, hc, hcw, hrep⟩ := ih (fun _ hx ↦ hsub (Set.mem_insert_of_mem _ hx))
      let D := (fun a : ℝ ↦ a • u) '' Set.Icc 0 1
      have hd : IsCompact D := isCompact_Icc.image (continuous_id.smul continuous_const)
      refine ⟨D + C, hd.add hc, ?_, ?_⟩
      · rintro _ ⟨_, ⟨a, _, rfl⟩, z, hz, rfl⟩
        exact W.add_mem (W.smul_mem a hw) (hcw hz)
      · intro x hx
        obtain ⟨a, v, hv, rfl⟩ := Submodule.mem_span_insert.mp hx
        obtain ⟨y, hy, z, hz, rfl⟩ := hrep v hv
        have ha : Int.fract a • u ∈ D :=
          ⟨_, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, rfl⟩
        refine ⟨⌊a⌋ • u + y, S.add_mem (S.zsmul_mem hu _) hy, _,
          Set.mem_add.mpr ⟨_, ha, z, hz, rfl⟩, ?_⟩
        rw [← Int.cast_smul_eq_zsmul ℝ, add_add_add_comm, ← add_smul, Int.floor_add_fract]
  have ht'' := h t (Finset.finite_toSet t) ht
  rwa [ht', hs] at ht''

namespace RightTranslations

variable {X G L : Type*} [Group G] [LieRing L] [LieAlgebra ℝ L]
    {R : RightTranslations G X} {x₀ : X} {expG : L → G} {I : LieIdeal ℝ L}

/-- A product is addition in exponential coordinates modulo any
ideal containing the bracket of its two inputs. -/
def ProductCongruence (expG : L → G) : Prop :=
  ∀ (I : LieIdeal ℝ L) (x y : L), ⁅x, y⁆ ∈ I →
    ∃ w ∈ I, expG x * expG y = expG (x + y + w)

theorem TwoStep.productCongruence (T : TwoStep expG) : ProductCongruence expG :=
  fun I x y h ↦ ⟨_, I.toSubmodule.smul_mem (2 : ℝ)⁻¹ h, T.product x y⟩

/-- The equivalence relation whose classes are right cosets of an ideal
in exponential coordinates. -/
def SameCoset (R : RightTranslations G X) (expG : L → G) (I : LieIdeal ℝ L)
    (x y : X) : Prop := ∃ v ∈ I, R.act (expG v) x = y

/-- The diagonal action on pairs of points. -/
def diagonal (R : RightTranslations G X) : RightTranslations G (X × X) where
  act g := Equiv.prodCongr (R.act g) (R.act g)
  one x := Prod.ext (R.one x.1) (R.one x.2)
  mul a b x := Prod.ext (R.mul a b x.1) (R.mul a b x.2)

theorem ExponentialLaws.inv (D : ExponentialLaws expG) (v : L) :
    expG (-v) = (expG v)⁻¹ := by
  have h := D.conjugate (z := v) (y := v) (by rw [lie_self, lie_zero])
  rw [lie_self, add_zero, mul_assoc] at h
  exact (inv_eq_of_mul_eq_one_right (mul_left_cancel (h.symm.trans (mul_one _).symm))).symm

theorem ExponentialLaws.act_neg (D : ExponentialLaws expG) (R : RightTranslations G X)
    (v : L) (x : X) : R.act (expG (-v)) (R.act (expG v) x) = x := by
  rw [← R.mul, D.inv, mul_inv_cancel, R.one]

theorem ExponentialLaws.coset_equivalence (D : ExponentialLaws expG)
    (P : ProductCongruence expG) (R : RightTranslations G X) (I : LieIdeal ℝ L) :
    Equivalence (R.SameCoset expG I) := by
  constructor
  · intro x
    exact ⟨0, I.zero_mem, by rw [D.zero, R.one]⟩
  · rintro x _ ⟨v, hv, rfl⟩
    exact ⟨-v, I.toSubmodule.neg_mem hv, D.act_neg R v x⟩
  · rintro x _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    obtain ⟨w, hw, he⟩ := P I u v (I.lie_mem hv)
    refine ⟨u + v + w, I.toSubmodule.add_mem (I.toSubmodule.add_mem hu hv) hw, ?_⟩
    rw [← he, R.mul]

theorem ExponentialLaws.translate_coset (D : ExponentialLaws expG)
    (P : ProductCongruence expG) {x y : X} (h : R.SameCoset expG I x y) (u : L) :
    R.SameCoset expG I (R.act (expG u) x) (R.act (expG u) y) := by
  obtain ⟨v, hv, rfl⟩ := h
  obtain ⟨w, hw, he⟩ := P I v u (by rw [← lie_skew]; exact I.toSubmodule.neg_mem (I.lie_mem hv))
  obtain ⟨t, ht, ht'⟩ := D.add I u (v + w) (I.toSubmodule.add_mem hv hw)
  rw [← add_assoc, add_comm u v] at ht'
  exact ⟨t, ht, by rw [← R.mul, ← R.mul, he, ht']⟩

/-- Bracketing lattice-spanned spaces preserves the spanning property. -/
private theorem span_lcs (S : AddSubgroup L) (hs : Submodule.span ℝ (S : Set L) = ⊤)
    (hb : ∀ x ∈ S, ∀ y ∈ S, ⁅x, y⁆ ∈ S)
    (hi : Submodule.span ℝ {x ∈ S | x ∈ I} = I.toSubmodule) (n : ℕ) :
    Submodule.span ℝ {x ∈ S | x ∈ LieSubmodule.lcs n I} = (LieSubmodule.lcs n I).toSubmodule := by
  induction n with
  | zero => exact hi
  | succ n ih =>
    refine le_antisymm (Submodule.span_le.mpr fun _ h ↦ h.2) ?_
    rw [LieSubmodule.lcs_succ, LieSubmodule.lieIdeal_oper_eq_linear_span']
    apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, y, hy, rfl⟩
    have hx' : x ∈ Submodule.span ℝ (S : Set L) := hs.symm ▸ Submodule.mem_top
    have hy' : y ∈ Submodule.span ℝ {x ∈ S | x ∈ LieSubmodule.lcs n I} := ih.symm ▸ hy
    apply lie_mem_of_span _ hx' hy'
    intro a ha b hb'
    exact Submodule.subset_span
      ⟨hb a ha b hb'.1, LieSubmodule.lie_mem_lie (LieSubmodule.mem_top a) hb'.2⟩

/-- Factor a sum modulo the next term of the lower central series.
The error can be placed between the two prescribed factors. -/
private theorem factor_sum (D : ExponentialLaws expG) (P : ProductCongruence expG)
    (I : LieIdeal ℝ L) (u v z : L) (hu : u ∈ I) (hv : v ∈ I)
    (hz : z ∈ ⁅(⊤ : LieIdeal ℝ L), I⁆) :
    ∃ w ∈ ⁅(⊤ : LieIdeal ℝ L), I⁆, expG (u + v + z) = expG u * expG w * expG v := by
  let J : LieIdeal ℝ L := ⁅(⊤ : LieIdeal ℝ L), I⁆
  have hm := I.toSubmodule.add_mem (I.toSubmodule.add_mem hu hv)
    ((LieSubmodule.lie_le_right _ _) hz)
  obtain ⟨e, he, h₁⟩ := P J (-u) (u + v + z)
    (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) hm)
  rw [add_assoc u, neg_add_cancel_left] at h₁
  obtain ⟨f, hf, h₂⟩ := P J (v + z + e) (-v)
    (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (I.toSubmodule.neg_mem hv))
  have h : v + z + e + -v = z + e := by abel
  rw [h] at h₂
  refine ⟨z + e + f, J.toSubmodule.add_mem (J.toSubmodule.add_mem hz he) hf, ?_⟩
  rw [← h₂, ← h₁, D.inv, D.inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul,
    mul_assoc, inv_mul_cancel, mul_one, add_assoc]

/-- Saturation of a set by all translations of a Lie ideal. -/
def saturation (R : RightTranslations G X) (expG : L → G)
    (I : LieIdeal ℝ L) (A : Set X) : Set X :=
  {y | ∃ x ∈ A, R.SameCoset expG I x y}

variable [TopologicalSpace X] [TopologicalSpace L] [IsTopologicalAddGroup L]
    [ContinuousSMul ℝ L] [FiniteDimensional ℝ L] [LieModule.IsNilpotent L L]

/-- Every layer of the lower central series of the ideal has compact
representatives modulo the given set and the next layer. -/
def CompactLayers (S : Set L) (I : LieIdeal ℝ L) : Prop :=
  ∀ n : ℕ, let J := LieSubmodule.lcs n I
    ∃ C : Set L, IsCompact C ∧ C ⊆ J ∧ ∀ v ∈ J,
      ∃ u ∈ S, ∃ c ∈ C, ∃ z ∈ ⁅(⊤ : LieIdeal ℝ L), J⁆, u + c + z = v

omit [LieModule.IsNilpotent L L] in
theorem compactLayers_of_lattice (S : AddSubgroup L)
    (hs : Submodule.span ℝ (S : Set L) = ⊤)
    (hb : ∀ x ∈ S, ∀ y ∈ S, ⁅x, y⁆ ∈ S)
    (hi : Submodule.span ℝ {x ∈ S | x ∈ I} = I.toSubmodule) :
    CompactLayers (S : Set L) I := by
  intro n
  obtain ⟨C, hc, hci, hr⟩ := compact_additive_representatives S _
    (span_lcs S hs hb hi n)
  refine ⟨C, hc, hci, ?_⟩
  intro v hv
  obtain ⟨u, hu, c, hc', he⟩ := hr v hv
  exact ⟨u, hu, c, hc', 0, LieSubmodule.zero_mem _, (add_zero _).trans he⟩

omit [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [FiniteDimensional ℝ L] in
/-- At each step reduce to compact representatives and then saturate
by the next term of the lower central series. -/
theorem ExponentialLaws.isCompact_saturation (D : ExponentialLaws expG)
    (P : ProductCongruence expG) (hj : Continuous (fun w : L × X ↦ R.act (expG w.1) w.2))
    (S : Set L) (hi : CompactLayers S I)
    {A : Set X} (ha : IsCompact A) (hp : ∀ v ∈ S, ∀ x ∈ A, R.act (expG v) x ∈ A) :
    IsCompact (R.saturation expG I A) := by
  obtain ⟨N, hbot⟩ := LieModule.IsNilpotent.nilpotent ℝ L L
  have hN : LieSubmodule.lcs N I = ⊥ := by
    change LieSubmodule.lcs N (⊤ : LieIdeal ℝ L) = ⊥ at hbot
    have h := LieSubmodule.lcs_sup (N₁ := I) (N₂ := ⊤) (k := N)
    rw [sup_top_eq, hbot, sup_bot_eq] at h
    exact h.symm
  suffices ∀ n ≤ N, IsCompact (R.saturation expG (LieSubmodule.lcs n I) A) from
    this 0 (Nat.zero_le N)
  intro n hn
  induction hn using Nat.decreasingInduction with
  | self =>
    rw [hN]
    have he : R.saturation expG ⊥ A = A := by
      ext x
      constructor
      · rintro ⟨y, hy, v, hv, rfl⟩
        rw [(LieSubmodule.mem_bot _).mp hv, D.zero, R.one]
        exact hy
      · intro hx
        exact ⟨x, hx, (D.coset_equivalence P R ⊥).refl x⟩
    rwa [he]
  | of_succ n _ ih =>
    let J := LieSubmodule.lcs n I
    let B := R.saturation expG (LieSubmodule.lcs (n + 1) I) A
    obtain ⟨C, hc, hcj, hr⟩ := hi n
    have he : R.saturation expG J A =
        (fun w : L × X ↦ R.act (expG w.1) w.2) '' (C ×ˢ B) := by
      ext y
      constructor
      · rintro ⟨x, hx, v, hv, rfl⟩
        obtain ⟨u, hu, c, hc', z, hz, rfl⟩ := hr v hv
        have huc := (J.toSubmodule.add_mem_iff_left ((LieSubmodule.lie_le_right _ _) hz)).mp hv
        have hu' := (J.toSubmodule.add_mem_iff_left (hcj hc')).mp huc
        obtain ⟨w, hw, h⟩ := factor_sum D P J u c z hu' (hcj hc') hz
        rw [h, R.mul, R.mul]
        refine ⟨(c, _), ⟨hc', ?_⟩, rfl⟩
        exact ⟨_, hp u hu x hx, w, by rw [LieSubmodule.lcs_succ]; exact hw, rfl⟩
      · rintro ⟨⟨c, z⟩, ⟨hc', x, hx, w, hw, rfl⟩, rfl⟩
        rw [LieSubmodule.lcs_succ] at hw
        have hw' : w ∈ J := (LieSubmodule.lie_le_right J ⊤) hw
        exact ⟨x, hx, (D.coset_equivalence P R J).trans
          (show R.SameCoset expG J x (R.act (expG w) x) from ⟨w, hw', rfl⟩) ⟨c, hcj hc', rfl⟩⟩
    rw [he]
    exact (hc.prod ih).image hj

omit [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [FiniteDimensional ℝ L] in
/-- Apply the saturation argument to the origin, and again to the
diagonal action on pairs to obtain the full closed coset relation. -/
theorem ExponentialLaws.isCompact_cosets_of_layers (D : ExponentialLaws expG)
    (P : ProductCongruence expG) (hj : Continuous (fun w : L × X ↦ R.act (expG w.1) w.2))
    (S : Set L) (hs : CompactLayers S ⊤) (hi : CompactLayers S I)
    (ho : ∀ x, ∃ v, R.act (expG v) x₀ = x)
    (hp : ∀ v ∈ S, R.act (expG v) x₀ = x₀) :
    IsCompact {p : X × X | R.SameCoset expG I p.1 p.2} := by
  let A := R.saturation expG I {x₀}
  have ha : IsCompact A := D.isCompact_saturation P hj S hi isCompact_singleton
    (fun v hv x hx ↦ by rw [Set.mem_singleton_iff.mp hx]; exact hp v hv)
  have hdiag : Continuous (fun w : L × (X × X) ↦ R.diagonal.act (expG w.1) w.2) :=
    (hj.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk
      (hj.comp (continuous_fst.prodMk continuous_snd.snd))
  let B := ({x₀} : Set X) ×ˢ A
  have hb' (v : L) (hv : v ∈ S) (p : X × X) (hp' : p ∈ B) :
      R.diagonal.act (expG v) p ∈ B := by
    obtain ⟨x, y⟩ := p
    obtain ⟨hx, z, hz, hzy⟩ := hp'
    have hx' : x = x₀ := hx
    have hz' : z = x₀ := hz
    subst x z
    exact ⟨hp _ hv, _, hp _ hv, D.translate_coset P hzy v⟩
  have he : {p : X × X | R.SameCoset expG I p.1 p.2} = R.diagonal.saturation expG ⊤ B := by
    ext ⟨x, y⟩
    constructor
    · intro h
      obtain ⟨u, rfl⟩ := ho x
      have h' := D.translate_coset P h (-u)
      change R.SameCoset expG I (R.act (expG (-u)) (R.act (expG u) x₀))
        (R.act (expG (-u)) y) at h'
      rw [D.act_neg] at h'
      refine ⟨(x₀, R.act (expG (-u)) y), ⟨rfl, x₀, rfl, h'⟩, u,
        LieSubmodule.mem_top _, Prod.ext rfl ?_⟩
      change R.act (expG u) (R.act (expG (-u)) y) = y
      simpa only [neg_neg] using D.act_neg R (-u) y
    · rintro ⟨⟨z, w⟩, ⟨hz, t, ht, htw⟩, u, _, hu⟩
      have hz' : z = x₀ := hz
      have ht' : t = x₀ := ht
      subst z t
      change R.SameCoset expG I (x, y).1 (x, y).2
      rw [← hu]
      exact D.translate_coset P htw u
  rw [he]
  exact D.isCompact_saturation P hdiag S hs (isCompact_singleton.prod ha) hb'

/-- The orbit of the origin by a rational ideal is compact. Apply
the same saturation argument on pairs to obtain compactness of the
entire coset relation. -/
theorem ExponentialLaws.isCompact_cosets (D : ExponentialLaws expG)
    (P : ProductCongruence expG) (hj : Continuous (fun w : L × X ↦ R.act (expG w.1) w.2))
    (S : AddSubgroup L) (hs : Submodule.span ℝ (S : Set L) = ⊤)
    (hb : ∀ x ∈ S, ∀ y ∈ S, ⁅x, y⁆ ∈ S)
    (hi : Submodule.span ℝ {x ∈ S | x ∈ I} = I.toSubmodule)
    (ho : ∀ x, ∃ v, R.act (expG v) x₀ = x)
    (hp : ∀ v ∈ S, R.act (expG v) x₀ = x₀) :
    IsCompact {p : X × X | R.SameCoset expG I p.1 p.2} := by
  apply D.isCompact_cosets_of_layers P hj S _ (compactLayers_of_lattice S hs hb hi) ho hp
  apply compactLayers_of_lattice S hs hb
  simp only [LieSubmodule.mem_top, and_true]
  exact hs

end RightTranslations

end SmoothDynamics.RankOne
