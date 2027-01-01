/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.Normed.Operator.Asymptotics
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Polynomial curves and return meshes in §5

A uniform degree bound survives passage to a pointwise limit. For a
sequence of finer integer meshes one can still interpolate at fixed
nodes by choosing the rescaling parameter to be a multiple of the return
time. The only convergence needed away from the nodes is along the mesh.
-/

@[expose] public section

open Filter Function Finset Polynomial Asymptotics
open scoped Topology fwdDiff

namespace SmoothDynamics.RankOne

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Polynomiality in linear coordinates, with a common degree bound. -/
def PolynomialCurve (d : ℕ) (f : ℝ → E) : Prop :=
  ∀ ℓ : Module.Dual ℝ E, ∃ p : ℝ[X], p.natDegree ≤ d ∧ ∀ t, ℓ (f t) = p.eval t

namespace PolynomialCurve

variable {d : ℕ} {f g : ℝ → E}

private theorem nodes_inj (s : Finset ℕ) :
    Set.InjOn (fun i : ℕ ↦ (i : ℝ)) (s : Set ℕ) := by
  intro i _ j _ h
  exact Nat.cast_injective (R := ℝ) h

private theorem interpolation_bound (r : ℕ → ℝ) (d : ℕ) :
    (Lagrange.interpolate (range (d + 1)) (fun i : ℕ ↦ (i : ℝ)) r).natDegree ≤ d := by
  rw [natDegree_le_iff_degree_le]
  simpa only [card_range, Nat.add_sub_cancel] using
    Lagrange.degree_interpolate_le r (nodes_inj (range (d + 1)))

private theorem interpolation_identity {p : ℝ[X]} (hp : p.natDegree ≤ d) :
    p = Lagrange.interpolate (range (d + 1)) (fun i : ℕ ↦ (i : ℝ))
      (fun i ↦ p.eval (i : ℝ)) := by
  refine Lagrange.eq_interpolate (nodes_inj _) (degree_le_natDegree.trans_lt ?_)
  rw [card_range, Nat.cast_withBot, Nat.cast_withBot, WithBot.coe_lt_coe]
  exact Nat.lt_succ_of_le hp

/-- Values at nonnegative integers determine a polynomial curve. -/
theorem ext_nat {d' : ℕ} (hf : PolynomialCurve d f) (hg : PolynomialCurve d' g)
    (h : ∀ n : ℕ, f n = g n) : f = g := by
  funext x
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℝ]
  intro ℓ
  obtain ⟨p, _, hp⟩ := hf ℓ
  obtain ⟨q, _, hq⟩ := hg ℓ
  have he : p = q := by
    apply p.eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono ?_
    rintro _ ⟨i, rfl⟩
    exact (hp _).symm.trans ((congrArg ℓ (h i)).trans (hq _))
  rw [map_sub, hp, hq, he, sub_self]

/-- When each limit point is sampled along a mesh, only the interpolation
nodes themselves have to be common to every mesh. -/
theorem limit_along {p : ℕ → ℝ[X]} {w : ℝ → ℝ} (hd : ∀ n, (p n).natDegree ≤ d)
    (hnodes : ∀ i : ℕ, Tendsto (fun n ↦ (p n).eval (i : ℝ)) atTop (𝓝 (w i)))
    (hmesh : ∀ t, ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 t) ∧
      Tendsto (fun n ↦ (p n).eval (u n)) atTop (𝓝 (w t))) :
    ∃ q : ℝ[X], q.natDegree ≤ d ∧ ∀ t, w t = q.eval t := by
  let I := range (d + 1)
  let a := fun i : ℕ ↦ (i : ℝ)
  let q := Lagrange.interpolate I a (fun i ↦ w i)
  refine ⟨q, interpolation_bound _ _, ?_⟩
  intro t
  obtain ⟨u, hu, ht⟩ := hmesh t
  apply tendsto_nhds_unique ht
  have hi (n : ℕ) : (p n).eval (u n) =
      ∑ i ∈ I, (p n).eval (i : ℝ) * (Lagrange.basis I a i).eval (u n) := by
    conv_lhs => rw [interpolation_identity (hd n)]
    simp only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C, I, a]
  simp only [hi, q, Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C]
  exact tendsto_finsetSum I fun i _ ↦
    (hnodes i).mul (((Lagrange.basis I a i).continuous.tendsto t).comp hu)

/-- Closure under pointwise limits of uniformly bounded degree. -/
theorem limit [FiniteDimensional ℝ E] {u : ℕ → ℝ → E}
    (hu : ∀ n, PolynomialCurve d (u n)) (ht : ∀ t, Tendsto (fun n ↦ u n t) atTop (𝓝 (f t))) :
    PolynomialCurve d f := by
  intro ℓ
  choose p hd hp using fun n ↦ hu n ℓ
  have hlim (t : ℝ) : Tendsto (fun n ↦ (p n).eval t) atTop (𝓝 (ℓ (f t))) := by
    simp only [← hp]
    exact (ℓ.continuous_of_finiteDimensional.tendsto _).comp (ht t)
  exact limit_along hd (fun i ↦ hlim i) (fun t ↦ ⟨_, tendsto_const_nhds, hlim t⟩)

/-- Closure of the admissibility condition for all left translates.
The degree bound can depend on the translate. -/
theorem translated_limit [FiniteDimensional ℝ E] {N : Type*} [Mul N] [TopologicalSpace N]
    [ContinuousMul N] {F : N → E} (hF : Continuous F) {γ : ℕ → ℝ → N} {τ : ℝ → N}
    (ht : ∀ t, Tendsto (fun n ↦ γ n t) atTop (𝓝 (τ t)))
    (h : ∀ z, ∃ k, ∀ n, PolynomialCurve k (fun t ↦ F (z * γ n t))) :
    ∀ z, ∃ k, PolynomialCurve k (fun t ↦ F (z * τ t)) := by
  intro z
  obtain ⟨k, hk⟩ := h z
  exact ⟨k, limit hk fun t ↦ (hF.tendsto _).comp (tendsto_const_nhds.mul (ht t))⟩

/-- A growth exponent controls the degree even if the implicit constant
depends on the polynomial. This makes admissibility uniform in a family
of curves of bounded logarithmic degree. -/
theorem degree_of_growth [FiniteDimensional ℝ E] {m : ℕ}
    (hf : PolynomialCurve d f) (hg : f =O[atTop] fun t ↦ t ^ m) : PolynomialCurve m f := by
  intro ℓ
  obtain ⟨p, _, hp⟩ := hf ℓ
  refine ⟨p, ?_, hp⟩
  by_contra! h
  have hne : p ≠ 0 := by
    intro he
    rw [he, natDegree_zero] at h
    exact (Nat.not_lt_zero _ h)
  have h₁ : p.eval =O[atTop] fun t ↦ t ^ m :=
    ((ℓ.toContinuousLinearMap.isBigO_comp f atTop).trans hg).congr_left hp
  have h₂ := p.isEquivalent_atTop_lead.symm.isBigO.trans h₁
  have hs : (fun t : ℝ ↦ t ^ m) =o[atTop] fun t ↦ p.leadingCoeff * t ^ p.natDegree :=
    IsLittleO.const_mul_right (leadingCoeff_ne_zero.mpr hne) (isLittleO_pow_pow_atTop_of_lt h)
  exact hs.not_isBigO ((eventually_gt_atTop (0 : ℝ)).mono
    (fun _ ht ↦ pow_ne_zero _ ht.ne')).frequently h₂

/-- Admissibility passes to limits once the growth exponents are bounded.
The polynomial degrees and growth constants can initially depend on
both the translation and the curve. -/
theorem translated_limit_of_growth [FiniteDimensional ℝ E] {N : Type*}
    [Mul N] [TopologicalSpace N] [ContinuousMul N] {F : N → E} (hF : Continuous F)
    {γ : ℕ → ℝ → N} {τ : ℝ → N} (ht : ∀ t, Tendsto (fun n ↦ γ n t) atTop (𝓝 (τ t)))
    (h : ∀ z n, ∃ k, PolynomialCurve k (fun t ↦ F (z * γ n t)))
    (hg : ∀ z, ∃ m : ℕ, ∀ n, (fun t ↦ F (z * γ n t)) =O[atTop] fun t ↦ t ^ m) :
    ∀ z, ∃ k, PolynomialCurve k (fun t ↦ F (z * τ t)) := by
  apply translated_limit hF ht
  intro z
  obtain ⟨m, hm⟩ := hg z
  refine ⟨m, ?_⟩
  intro n
  obtain ⟨k, hk⟩ := h z n
  exact hk.degree_of_growth (hm n)

/-- Linear maps commute with iterated differences. -/
theorem map_diff {A F : Type*} [AddCommMonoid A] [AddCommGroup F] [Module ℝ F]
    (L : E →ₗ[ℝ] F) (a : A) (u : A → E) (k : ℕ) (x : A) :
    L (Δ_[a]^[k] u x) = Δ_[a]^[k] (L ∘ u) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp only [iterate_succ_apply', fwdDiff, map_sub, ih]

/-- The unit-step difference restricts to the integer grid. -/
theorem diff_int {A : Type*} [AddCommGroup A] (u : ℝ → A) (k : ℕ) (j : ℤ) :
    Δ_[(1 : ℤ)]^[k] (fun i ↦ u (i : ℝ)) j = Δ_[(1 : ℝ)]^[k] u (j : ℝ) := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    simp only [iterate_succ_apply', fwdDiff, ih, Int.cast_add, Int.cast_one]

/-- A polynomial curve of degree at most `d` has vanishing differences of order `d + 1`. -/
theorem diff_zero (hf : PolynomialCurve d f) : Δ_[(1 : ℝ)]^[d + 1] f = 0 := by
  funext x
  rw [Pi.zero_apply, ← Module.forall_dual_apply_eq_zero_iff ℝ]
  intro ℓ
  obtain ⟨p, hp, he⟩ := hf ℓ
  have h : ℓ ∘ f = p.eval := funext he
  rw [map_diff, h, Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (Nat.lt_succ_of_le hp)]
  rfl

private theorem zero_of_initial {v : ℤ → ℝ} {k : ℕ}
    (h : Δ_[(1 : ℤ)]^[k] v = 0) (h₀ : ∀ i : ℕ, i < k → v i = 0) : v = 0 := by
  induction k generalizing v with
  | zero => exact h
  | succ k ih =>
    rw [iterate_succ_apply] at h
    have hd := ih h (fun i hi ↦ by
      rw [fwdDiff, ← Nat.cast_succ, h₀ (i + 1) (Nat.succ_lt_succ hi),
        h₀ i (Nat.lt_succ_of_lt hi), sub_self])
    have hs (j : ℤ) : v (j + 1) = v j := sub_eq_zero.mp (congrFun hd j)
    funext j
    change v j = 0
    induction j using Int.induction_on with
    | zero => simpa only [Nat.cast_zero] using h₀ 0 (Nat.zero_lt_succ _)
    | succ i hi => exact (hs _).trans hi
    | pred i hi => rw [← hs, sub_add_cancel, hi]

/-- A two-sided sequence with vanishing differences of order `d + 1` is
the restriction of a polynomial of degree at most `d`. -/
theorem interpolate_int {v : ℤ → ℝ} (h : Δ_[(1 : ℤ)]^[d + 1] v = 0) :
    ∃ p : ℝ[X], p.natDegree ≤ d ∧ ∀ j : ℤ, v j = p.eval (j : ℝ) := by
  let I := range (d + 1)
  let r := fun i : ℕ ↦ v (i : ℤ)
  let p := Lagrange.interpolate I (fun i : ℕ ↦ (i : ℝ)) r
  have hp : p.natDegree ≤ d := interpolation_bound r _
  refine ⟨p, hp, ?_⟩
  let u := fun j : ℤ ↦ p.eval (j : ℝ)
  have hu : Δ_[(1 : ℤ)]^[d + 1] u = 0 := by
    funext j
    rw [show u = (fun i : ℤ ↦ p.eval (i : ℝ)) from rfl, diff_int p.eval,
      Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (Nat.lt_succ_of_le hp)]
    rfl
  have hsub : v - u = 0 := by
    apply zero_of_initial (k := d + 1)
    · have hh := fwdDiff_iter_add (1 : ℤ) (v - u) u (d + 1)
      rwa [sub_add_cancel, h, hu, add_zero, eq_comm] at hh
    intro i hi
    change v i - p.eval ((i : ℤ) : ℝ) = 0
    rw [Int.cast_natCast]
    exact sub_eq_zero.mpr (Lagrange.eval_interpolate_at_node r (nodes_inj I)
      (mem_range.mpr hi)).symm
  exact congrFun (sub_eq_zero.mp hsub)

end PolynomialCurve

/-- The rescaling `T = q(n+1)` gives mesh points `qj/T = j/(n+1)`. -/
noncomputable def returnMesh (n : ℕ) (j : ℤ) : ℝ := (j : ℝ) / ((n : ℝ) + 1)

/-- Approximate a prescribed real parameter on every mesh. -/
theorem exists_return_index (t : ℝ) :
    ∃ j : ℕ → ℤ, Tendsto (fun n ↦ returnMesh n (j n)) atTop (𝓝 t) := by
  refine ⟨fun n ↦ ⌊t * ((n : ℝ) + 1)⌋, ?_⟩
  have hl : Tendsto (fun n : ℕ ↦ t - 1 / ((n : ℝ) + 1)) atTop (𝓝 t) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := t)).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds ?_ ?_
  · intro n
    change t - 1 / ((n : ℝ) + 1) ≤ (⌊t * ((n : ℝ) + 1)⌋ : ℝ) / ((n : ℝ) + 1)
    rw [le_div_iff₀ (by positivity), sub_mul,
      div_mul_cancel₀ _ (by positivity)]
    exact (sub_lt_iff_lt_add.mpr (Int.lt_floor_add_one _)).le
  · intro n
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < n + 1)).mpr (Int.floor_le _)

variable {d : ℕ}

/-- A limit of bounded-degree polynomial sequences, observed on the
return meshes, is a polynomial in real time. -/
theorem polynomial_of_return_mesh {v : ℕ → ℤ → ℝ} {w : ℝ → ℝ}
    (hd : ∀ n, Δ_[(1 : ℤ)]^[d + 1] (v n) = 0)
    (hw : ∀ (j : ℕ → ℤ) (t : ℝ), Tendsto (fun n ↦ returnMesh n (j n)) atTop (𝓝 t) →
      Tendsto (fun n ↦ v n (j n)) atTop (𝓝 (w t))) :
    ∃ q : ℝ[X], q.natDegree ≤ d ∧ ∀ t, w t = q.eval t := by
  choose p hp he using fun n ↦ PolynomialCurve.interpolate_int (hd n)
  let P := fun n ↦ (p n).comp (C ((n : ℝ) + 1) * X)
  have hP (n : ℕ) : (P n).natDegree ≤ d := by
    refine natDegree_comp_le.trans ((Nat.mul_le_mul_left _ natDegree_mul_le).trans ?_)
    simpa only [natDegree_C, natDegree_X, zero_add, mul_one] using hp n
  have hmesh (n : ℕ) (i : ℤ) : (P n).eval (returnMesh n i) = v n i := by
    dsimp only [P]
    rw [he, eval_comp, eval_mul, eval_C, eval_X, returnMesh,
      mul_div_cancel₀ _ (by positivity)]
  refine PolynomialCurve.limit_along hP ?_ ?_
  · intro i
    let j := fun n : ℕ ↦ (i : ℤ) * ((n : ℤ) + 1)
    have hj (n : ℕ) : returnMesh n (j n) = (i : ℝ) := by
      dsimp only [j]
      rw [returnMesh, Int.cast_mul, Int.cast_add, Int.cast_natCast,
        Int.cast_natCast, Int.cast_one, mul_div_cancel_right₀ _ (by positivity)]
    have ht := hw j i (by simp only [hj]; exact tendsto_const_nhds)
    simpa only [← hmesh, hj] using ht
  · intro t
    obtain ⟨j, hj⟩ := exists_return_index t
    exact ⟨_, hj, by simpa only [hmesh] using hw j t hj⟩

end SmoothDynamics.RankOne
