/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.Observable
public import SmoothDynamics.RankOne.QuotientAction
public import SmoothDynamics.RankOne.PeriodicFactor
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# A boundedness criterion for the displacement of an observable

If the zero set contains no entire line, then vectors giving the same
observations at every real scale form a bounded set. This argument uses
only continuity and compactness of the unit sphere. An invariant lattice
then converts the bound to periodicity, and the absence of torsion in
the spectrum converts periodicity to triviality.
-/

@[expose] public section

open Filter Function Set Metric
open scoped Topology

namespace SmoothDynamics.RankOne

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- Bound the orbit of one vector. The observation need not be a norm or
even separate points away from the origin. -/
theorem bounded_equal_observations {p : E → ℝ} (hc : Continuous p)
    (hz : ∀ z, NullLine p z → z = 0) (x : E) :
    ∃ B : ℝ, ∀ y : E, (∀ t : ℝ, p (t • y) = p (t • x)) → ‖y‖ ≤ B := by
  by_contra! h
  let y (n : ℕ) : E := Classical.choose (h (n : ℝ))
  have hy (n : ℕ) : ∀ t : ℝ, p (t • y n) = p (t • x) :=
    (Classical.choose_spec (h (n : ℝ))).1
  have hb (n : ℕ) : (n : ℝ) < ‖y n‖ := (Classical.choose_spec (h (n : ℝ))).2
  let u : ℕ → E := fun n ↦ ‖y n‖⁻¹ • y n
  have hu (n : ℕ) : u n ∈ sphere (0 : E) 1 := by
    have hn := lt_of_le_of_lt (Nat.cast_nonneg n) (hb n)
    rw [mem_sphere, dist_zero_right]
    dsimp only [u]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
  obtain ⟨z, hzs, φ, hφ, hl⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq hu
  have hd : Tendsto (fun n ↦ ‖y n‖) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (hb n).le) tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n ↦ ‖y (φ n)‖⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (hd.comp hφ.tendsto_atTop)
  have hzero : NullLine p z := by
    intro t
    have h₁ : Tendsto (fun n ↦ p (t • u (φ n))) atTop (𝓝 (p (t • z))) :=
      (hc.tendsto _).comp (hl.const_smul t)
    have h₂ : Tendsto (fun n ↦ (t * ‖y (φ n)‖⁻¹) • x) atTop (𝓝 (0 : E)) := by
      simpa only [mul_zero, zero_smul] using (hinv.const_mul t).smul_const x
    have he : ∀ n : ℕ, p (t • u (φ n)) = p ((t * ‖y (φ n)‖⁻¹) • x) := by
      intro n
      dsimp only [u]
      rw [smul_smul]
      exact hy (φ n) _
    have h₃ : Tendsto (fun n ↦ p ((t * ‖y (φ n)‖⁻¹) • x)) atTop (𝓝 (p (t • z))) :=
      h₁.congr he
    exact tendsto_nhds_unique h₃ ((hc.tendsto _).comp h₂)
  rw [hz z hzero, mem_sphere, dist_self] at hzs
  exact zero_ne_one hzs

variable {L : Type*} [AddCommGroup L] [Module ℝ L]

/-- An injective map of a discrete set returns each point with a bounded
orbit to itself. The lattice is only required to be finite in bounded balls. -/
theorem periodic_of_bounded_orbit (a : L → ℝ) (S : Set L)
    (hf : ∀ B : ℝ, {y ∈ S | a y ≤ B}.Finite)
    {T : Module.End ℝ L} (hi : Injective T) (hm : MapsTo T S S) {x : L} (hx : x ∈ S)
    (hb : ∃ B : ℝ, ∀ n : ℕ, a ((T ^ n) x) ≤ B) :
    ∃ n : ℕ, 0 < n ∧ (T ^ n) x = x := by
  obtain ⟨B, hb⟩ := hb
  have hp (n : ℕ) : (T ^ n) x ∈ S := by
    induction n with
    | zero =>
      rw [pow_zero, one_apply_eq_self]
      exact hx
    | succ n ih =>
      rw [pow_succ']
      exact hm ih
  have hr : MapsTo (fun n : ℕ ↦ (T ^ n) x) univ {y ∈ S | a y ≤ B} :=
    fun n _ ↦ ⟨hp n, hb n⟩
  obtain ⟨j, _, k, _, hne, he⟩ :=
    (Set.infinite_univ (α := ℕ)).exists_ne_map_eq_of_mapsTo hr (hf B)
  have hret (m n : ℕ) (hlt : m < n) (heq : (T ^ m) x = (T ^ n) x) :
      ∃ i : ℕ, 0 < i ∧ (T ^ i) x = x := by
    have hinj (l : ℕ) : Injective (T ^ l : Module.End ℝ L) := by
      induction l with
      | zero =>
        rw [pow_zero]
        exact injective_id
      | succ l ih =>
        rw [pow_succ]
        exact ih.comp hi
    refine ⟨n - m, Nat.sub_pos_of_lt hlt, hinj m ?_⟩
    change (T ^ m * T ^ (n - m)) x = (T ^ m) x
    rwa [← pow_add, Nat.add_sub_of_le hlt.le, eq_comm]
  rcases lt_or_gt_of_ne hne with hjk | hkj
  · exact hret j k hjk he
  · exact hret k j hkj he.symm

variable [TopologicalSpace L]

/-- We may measure boundedness in any linear coordinates. This avoids
choosing a second normed structure on the Lie algebra. -/
theorem bounded_in_coordinates {p : L → ℝ} (hc : Continuous p)
    (hn : ∀ z, NullLine p z → z = 0) (e : L ≃ₗ[ℝ] E) (he : Continuous e.symm)
    {T : Module.End ℝ L} (ht : ∀ y, p (T y) = p y) (x : L) :
    ∃ B : ℝ, ∀ n : ℕ, ‖e ((T ^ n) x)‖ ≤ B := by
  have hzero (z : E) (hz : NullLine (p ∘ e.symm) z) : z = 0 := by
    apply e.symm.injective
    rw [map_zero]
    apply hn
    intro t
    simpa only [Function.comp_apply, map_zero, map_smul] using hz t
  obtain ⟨B, hb⟩ := bounded_equal_observations (hc.comp he) hzero (e x)
  refine ⟨B, fun n ↦ hb _ (fun t ↦ ?_)⟩
  simp only [Function.comp_apply, map_smul, LinearEquiv.symm_apply_apply]
  induction n with
  | zero => rw [pow_zero, one_apply_eq_self]
  | succ n ih =>
    rw [pow_succ']
    change p (t • T ((T ^ n) x)) = _
    rw [← map_smul, ht, ih]

section Lattice

variable {F : Type*} [Field F] [Algebra ℝ F] [CharZero F] [IsAlgClosed F]

/-- On a spanning discrete set, boundedness and the torsion convention
force the induced map to be the identity. -/
theorem trivial_of_lattice [FiniteDimensional ℝ L] {p : L → ℝ} (hc : Continuous p)
    (hn : ∀ z, NullLine p z → z = 0) (e : L ≃ₗ[ℝ] E) (he : Continuous e.symm)
    (S : Set L) (hs : Submodule.span ℝ S = ⊤)
    (hf : ∀ B : ℝ, {y ∈ S | ‖e y‖ ≤ B}.Finite)
    (T : Module.End ℝ L) (hi : Injective T) (hm : MapsTo T S S)
    (ht : ∀ y, p (T y) = p y) (hT : NoTorsionEigenvalues (T.baseChange F)) :
    T = 1 := by
  apply LinearMap.ext_on hs
  intro x hx
  obtain ⟨n, hpos, hr⟩ := periodic_of_bounded_orbit (fun y ↦ ‖e y‖) S hf hi hm hx
    (bounded_in_coordinates hc hn e he ht x)
  exact fixed_of_noTorsion_baseChange hT hpos hr

/-- Apply the argument to the induced linear action on the quotient by
the connected normal core of the stabilizer of one observable. -/
theorem TranslationData.lattice_trivial
    {X G : Type*} [TopologicalSpace X] [CompactSpace X]
    [LieRing G] [LieAlgebra ℝ G] [LieModule.IsNilpotent G G] [FiniteDimensional ℝ G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [ContinuousSMul ℝ G]
    {A : G → Equiv.Perm X} {φ : X → ℝ} (d : TranslationData A φ)
    (hcenter : ∀ z, (∀ t : ℝ, ∀ x, φ (A (t • z) x) = φ x) → (∀ y : G, ⁅z, y⁆ = 0) → z = 0)
    (e : G ≃ₗ[ℝ] E) (he : Continuous e.symm)
    (S : Set G) (hs : Submodule.span ℝ S = ⊤)
    (hf : ∀ B : ℝ, {y ∈ S | ‖e y‖ ≤ B}.Finite)
    (T : Module.End ℝ G) (hi : Injective T) (hm : MapsTo T S S)
    (hT : NoTorsionEigenvalues (T.baseChange F))
    (g : Equiv.Perm X) (hg : ∀ x, φ (g x) = φ x)
    (ht : ∀ y x, φ (A (T y) (g x)) = φ (g (A y x))) : T = 1 :=
  trivial_of_lattice d.displacement_continuous
    (no_nullLine_of_no_central d.displacement_continuous
      (fun z hz ↦ hcenter z ((d.null_iff z).mp hz)) d.conjugation_invariance)
    e he S hs hf T hi hm (d.displacement_invariant T g hg ht) hT

end Lattice

section Discreteness

/-- A sequence of periods converging to zero is eventually zero if the
observable has no null lines. The periods need only be invisible at
integer multiples, with no additivity assumption on the observable. -/
theorem eventually_zero_of_integer_multiples {p : E → ℝ}
    (hc : Continuous p) (hz : ∀ z, NullLine p z → z = 0)
    {x : ℕ → E} (hx : Tendsto x atTop (𝓝 0))
    (hp : ∀ᶠ n in atTop, ∀ m : ℤ, p (m • x n) = p 0) :
    ∀ᶠ n in atTop, x n = 0 := by
  by_contra hn
  obtain ⟨u, hu, hne⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  let y (n : ℕ) := x (u n)
  have hpos (n : ℕ) : 0 < ‖y n‖ := norm_pos_iff.mpr (hne n)
  let w (n : ℕ) := ‖y n‖⁻¹ • y n
  have hw (n : ℕ) : w n ∈ sphere (0 : E) 1 := by
    rw [mem_sphere, dist_zero_right]
    dsimp only [w]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hpos n).le),
      inv_mul_cancel₀ (hpos n).ne']
  obtain ⟨z, hzs, v, hv, hl⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq hw
  have hvu := hu.tendsto_atTop.comp hv.tendsto_atTop
  have hd : Tendsto (fun n ↦ ‖y (v n)‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp (hx.comp hvu)
  have hnull : NullLine p z := by
    intro t
    let m (n : ℕ) : ℤ := ⌊t / ‖y (v n)‖⌋
    have hscale : Tendsto (fun n ↦ (m n : ℝ) * ‖y (v n)‖) atTop (𝓝 t) := by
      have ht : Tendsto (fun n ↦ t - ‖y (v n)‖) atTop (𝓝 t) := by
        simpa only [sub_zero] using hd.const_sub t
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds ?_ ?_
      · intro n
        have h := mul_le_mul_of_nonneg_right
          (Int.lt_floor_add_one (t / ‖y (v n)‖)).le (hpos (v n)).le
        rw [div_mul_cancel₀ _ (hpos _).ne', add_mul, one_mul] at h
        exact sub_le_iff_le_add.mpr h
      · intro n
        exact (le_div_iff₀ (hpos (v n))).mp (Int.floor_le _)
    have hline : Tendsto (fun n ↦ m n • y (v n)) atTop (𝓝 (t • z)) := by
      apply (hscale.smul hl).congr
      intro n
      dsimp only [Function.comp_apply, w]
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ (hpos _).ne', mul_one, Int.cast_smul_eq_zsmul]
    have hconst : Tendsto (fun _ : ℕ ↦ p 0) atTop (𝓝 (p (t • z))) := by
      apply ((hc.tendsto _).comp hline).congr'
      filter_upwards [hvu.eventually hp] with n h
      exact h (m n)
    exact tendsto_nhds_unique hconst tendsto_const_nhds
  rw [hz z hnull, mem_sphere, dist_self] at hzs
  exact zero_ne_one hzs

omit [NormedSpace ℝ E] in
private theorem finite_of_eventually_eq_zero (S : AddSubgroup E)
    (hS : ∀ y : ℕ → E, (∀ n, y n ∈ S) → Tendsto y atTop (𝓝 0) → ∀ᶠ n in atTop, y n = 0)
    (B : ℝ) : {y ∈ S | ‖y‖ ≤ B}.Finite := by
  by_contra hi
  let u := Set.Infinite.natEmbedding _ hi
  let y (n : ℕ) : E := u n
  have hy (n : ℕ) : y n ∈ closedBall (0 : E) B := by
    rw [mem_closedBall, dist_zero_right]
    exact (u n).property.2
  obtain ⟨z, _, v, hv, hl⟩ := (isCompact_closedBall (0 : E) B).tendsto_subseq hy
  have hd : Tendsto (fun n ↦ y (v (n + 1)) - y (v n)) atTop (𝓝 0) := by
    simpa only [sub_self, Function.comp_apply] using (hl.comp (tendsto_add_atTop_nat 1)).sub hl
  obtain ⟨n, hn⟩ := (hS _ (fun n ↦
    S.sub_mem (u (v (n + 1))).property.1 (u (v n)).property.1) hd).exists
  exact Nat.succ_ne_self n (hv.injective (u.injective (Subtype.ext (sub_eq_zero.mp hn))))

variable {A : Type*} [LieRing A] [LieAlgebra ℝ A] [FiniteDimensional ℝ A]
    [LieModule.IsNilpotent A A] [FiniteDimensional ℝ E]

/-- A bracket-stable additive lattice projects discretely if its elements
central modulo the kernel have zero displacement, and the displacement
has no null lines on the quotient. Induction up the lower central series
reduces any sequence approaching zero to the central case. -/
theorem finite_projected_lattice (S : AddSubgroup A) (hs : Submodule.span ℝ (S : Set A) = ⊤)
    (hb : ∀ x ∈ S, ∀ y ∈ S, ⁅x, y⁆ ∈ S)
    (π : A →ₗ[ℝ] E) (hπ : Surjective π)
    (hi : ∀ y x : A, π x = 0 → π ⁅y, x⁆ = 0)
    {p : E → ℝ} (hc : Continuous p) (hz : ∀ z, NullLine p z → z = 0)
    (hp : ∀ x ∈ S, (∀ y : A, π ⁅y, x⁆ = 0) → p (π x) = p 0)
    (B : ℝ) : {y ∈ S.map π.toAddMonoidHom | ‖y‖ ≤ B}.Finite := by
  obtain ⟨s, he⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hπ)
  have hsec (z : E) : π (s z) = z := LinearMap.congr_fun he z
  obtain ⟨t, ht, _, hspan, _⟩ :=
    Submodule.exists_finset_span_eq_linearIndepOn ℝ (S : Set A)
  obtain ⟨N, hN⟩ := LieModule.IsNilpotent.nilpotent ℝ A A
  have hseq (j : ℕ) (hj : j ≤ N) (x : ℕ → A) (hx : ∀ n, x n ∈ S)
      (hmem : ∀ n, x n ∈ LieModule.lowerCentralSeries ℝ A A j)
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
      have hall : ∀ᶠ n in atTop, ∀ y ∈ t, π ⁅y, x n⁆ = 0 := by
        apply (eventually_all_finset t).mpr
        intro y hy
        apply ih (fun n ↦ ⁅y, x n⁆) (fun n ↦ hb y (ht hy) _ (hx n))
        · intro n
          rw [LieModule.lowerCentralSeries_succ]
          exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top y) (hmem n)
        · let f := π.comp ((LieModule.toEnd ℝ A A y).comp s)
          have h0 : Tendsto (fun n ↦ f (π (x n))) atTop (𝓝 0) := by
            simpa only [map_zero, Function.comp_def] using
              (f.continuous_of_finiteDimensional.tendsto 0).comp hl
          apply h0.congr
          intro n
          have h := hi y (s (π (x n)) - x n) (by rw [map_sub, hsec, sub_self])
          rw [lie_sub, map_sub, sub_eq_zero] at h
          exact h
      apply eventually_zero_of_integer_multiples hc hz hl
      filter_upwards [hall] with n hn
      intro m
      rw [← map_zsmul]
      apply hp _ (S.zsmul_mem (hx n) m)
      have heq : π.comp (LieModule.toEnd ℝ A A (x n)) = 0 := by
        apply LinearMap.ext_on (hspan.trans hs)
        intro y hy
        change π ⁅x n, y⁆ = 0
        rw [← lie_skew, map_neg, hn y hy, neg_zero]
      intro y
      have h : π ⁅x n, y⁆ = 0 := LinearMap.congr_fun heq y
      rw [← Int.cast_smul_eq_zsmul ℝ, lie_smul, map_smul, ← lie_skew, map_neg, h,
        neg_zero, smul_zero]
  apply finite_of_eventually_eq_zero
  intro y hy hl
  choose x hx heq using fun n ↦ AddSubgroup.mem_map.mp (hy n)
  have he' : ∀ n, π (x n) = y n := heq
  have hl' : Tendsto (fun n ↦ π (x n)) atTop (𝓝 0) := hl.congr fun n ↦ (he' n).symm
  simpa only [he'] using hseq 0 (Nat.zero_le N) x hx (fun _ ↦ LieSubmodule.mem_top _) hl'

variable [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousSMul ℝ A]

omit [LieModule.IsNilpotent A A] in
/-- A spanning invariant set suffices when its projection is finite in
bounded balls. The finiteness proof may use the descended displacement
and the absence of null lines. -/
theorem displacement_mem_of_finite_projection (S : Set A)
    (hs : Submodule.span ℝ S = ⊤)
    (I : LieIdeal ℝ A) {p : A → ℝ} (hc : Continuous p) (hz : ∀ z, z ∈ I ↔ NullLine p z)
    (ha : ∀ y z : A, z ∈ I → p (y + z) = p y)
    (hp : ∀ x ∈ S, (∀ y : A, ⁅y, x⁆ ∈ I) → p x = p 0)
    (T : Module.End ℝ A) (ht : ∀ x, p (T x) = p x) (hsurj : Surjective T)
    (hm : MapsTo T (S : Set A) S)
    (hf : ∀ n : ℕ, 0 < n → ∀ x, (T ^ n) x = x → T x = x)
    (π : A →ₗ[ℝ] E) (hr : Surjective π) (hker : ∀ x : A, π x = 0 ↔ x ∈ I)
    (hfinite : ∀ q : E → ℝ, Continuous q → (∀ z, NullLine q z → z = 0) →
      (∀ x ∈ S, (∀ y : A, ⁅y, x⁆ ∈ I) → q (π x) = q 0) →
        ∀ B : ℝ, {y ∈ π '' S | ‖y‖ ≤ B}.Finite) :
    ∀ x, T x - x ∈ I := by
  obtain ⟨s, he⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hr)
  have hsec (z : E) : π (s z) = z := LinearMap.congr_fun he z
  have hsI (x : A) : s (π x) - x ∈ I :=
    (hker _).mp (by rw [map_sub, hsec, sub_self])
  let q := p ∘ s
  have hq : Continuous q := hc.comp s.continuous_of_finiteDimensional
  have hπ (x : A) : q (π x) = p x := by
    simpa only [q, Function.comp_apply, add_sub_cancel] using ha x _ (hsI x)
  have hzero (z : E) (h : NullLine q z) : z = 0 := by
    rw [← hsec z, hker, hz]
    intro t
    simpa only [q, Function.comp_apply, map_smul, map_zero] using h t
  have hfin := hfinite q hq hzero (fun x hx h ↦ by
    rw [hπ, hp x hx h]
    simp only [q, Function.comp_apply, map_zero])
  let B := π.comp (T.comp s)
  have hcon : Semiconj π T B := by
    intro x
    have h : T (s (π x) - x) ∈ I := by
      rw [hz]
      intro t
      rw [← map_smul, ht]
      exact (hz _).mp (hsI x) t
    rw [← hker, map_sub, map_sub, sub_eq_zero] at h
    exact h.symm
  have hinj : Injective B := LinearMap.injective_iff_surjective.mpr (by
    intro z
    obtain ⟨y, rfl⟩ := hr z
    obtain ⟨x, rfl⟩ := hsurj y
    exact ⟨π x, (hcon x).symm⟩)
  have hinv (y : E) : q (B y) = q y := by
    obtain ⟨x, rfl⟩ := hr y
    rw [← hcon x, hπ, ht, hπ]
  let P := π '' S
  have hmap : MapsTo B (P : Set E) P := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨T x, hm hx, hcon x⟩
  have hfix : π.comp T = π := by
    apply LinearMap.ext_on hs
    intro x hx
    have hmem : π x ∈ P := ⟨x, hx, rfl⟩
    obtain ⟨n, hn, heq⟩ := periodic_of_bounded_orbit (fun y ↦ ‖y‖) P hfin hinj hmap hmem
      (bounded_in_coordinates hq hzero (LinearEquiv.refl ℝ E) continuous_id hinv (π x))
    exact (hcon x).trans (fixed_in_factor hcon hr hn (hf n hn) heq)
  intro x
  rw [← hker, map_sub, sub_eq_zero]
  exact LinearMap.congr_fun hfix x

/-- A symmetry preserving a spanning bracket-stable lattice acts trivially
modulo the null ideal. Only lattice elements central modulo that ideal need
to have zero displacement. All spectral assumptions are made upstairs. -/
theorem displacement_mem_of_lattice (S : AddSubgroup A)
    (hs : Submodule.span ℝ (S : Set A) = ⊤)
    (hb : ∀ x ∈ S, ∀ y ∈ S, ⁅x, y⁆ ∈ S)
    (I : LieIdeal ℝ A) {p : A → ℝ} (hc : Continuous p) (hz : ∀ z, z ∈ I ↔ NullLine p z)
    (ha : ∀ y z : A, z ∈ I → p (y + z) = p y)
    (hp : ∀ x ∈ S, (∀ y : A, ⁅y, x⁆ ∈ I) → p x = p 0)
    (T : Module.End ℝ A) (ht : ∀ x, p (T x) = p x) (hsurj : Surjective T)
    (hm : MapsTo T (S : Set A) S)
    (hf : ∀ n : ℕ, 0 < n → ∀ x, (T ^ n) x = x → T x = x) :
    ∀ x, T x - x ∈ I := by
  let e := (Module.finBasis ℝ (A ⧸ I.toSubmodule)).equivFun
  let π := e.toLinearMap.comp I.toSubmodule.mkQ
  have hker (x : A) : π x = 0 ↔ x ∈ I := by
    change e (I.toSubmodule.mkQ x) = 0 ↔ x ∈ I
    rw [map_eq_zero_iff _ e.injective, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    rfl
  have hr := e.surjective.comp I.toSubmodule.mkQ_surjective
  apply displacement_mem_of_finite_projection S hs I hc hz ha hp T ht hsurj hm hf π hr hker
  intro q hq hzero h
  exact finite_projected_lattice S hs hb π hr
    (fun y x hx ↦ (hker _).mpr (I.lie_mem ((hker _).mp hx))) hq hzero
    (fun x hx hy ↦ h x hx (fun y ↦ (hker _).mp (hy y)))

end Discreteness

end SmoothDynamics.RankOne
