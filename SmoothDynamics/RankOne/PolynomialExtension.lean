/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.TwistedReturns
public import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# From integer returns to real time

The polynomial extension in §5 can be written with the finite binomial
formula for powers of a unipotent operator. The formula is a polynomial
in the time parameter, and the values at the returns determine it. We
use the ambient dimension as a uniform truncation order, even when the
degrees of the individual orbits are not known to be uniformly bounded.
-/

@[expose] public section

open Filter Function Finset Polynomial
open scoped Topology fwdDiff

namespace SmoothDynamics.RankOne

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The finite binomial polynomial for the real powers of `R` on its
generalized one-space. It is defined on the ambient space for convenience. -/
noncomputable def unipotentPower (R : Module.End ℝ E) (t : ℝ) : Module.End ℝ E :=
  ∑ k ∈ range (Module.finrank ℝ E), ((descPochhammer ℝ k).eval t / k.factorial) • (R - 1) ^ k

/-- The real powers are polynomial in the parameter. -/
theorem polynomial_unipotentPower (R : Module.End ℝ E) (x : E) :
    PolynomialCurve (Module.finrank ℝ E) (fun t ↦ unipotentPower R t x) := by
  intro ℓ
  let c := fun k : ℕ ↦ ℓ (((R - 1) ^ k) x) / k.factorial
  refine ⟨∑ k ∈ range (Module.finrank ℝ E), descPochhammer ℝ k * C (c k), ?_, ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ ?_
    intro k hk
    exact (natDegree_mul_C_le _ _).trans ((descPochhammer_natDegree ℝ k).le.trans
      (mem_range.mp hk).le)
  intro t
  simp only [unipotentPower, LinearMap.sum_apply, LinearMap.smul_apply, map_sum,
    map_smul, smul_eq_mul, eval_finsetSum, eval_mul, eval_C, c]
  exact sum_congr rfl fun i _ ↦ by ring

namespace PolynomialCurve

variable {R : Module.End ℝ E} {d : ℕ} {f : ℝ → E}

/-- Reparametrize by any constant, in particular the return time. -/
theorem rescale (hf : PolynomialCurve d f) (q : ℝ) : PolynomialCurve d (fun t ↦ f (q * t)) := by
  intro ℓ
  obtain ⟨p, hp, he⟩ := hf ℓ
  refine ⟨p.comp (C q * X), ?_, ?_⟩
  · refine natDegree_comp_le.trans ((Nat.mul_le_mul_left _ natDegree_mul_le).trans ?_)
    simpa only [natDegree_C, natDegree_X, zero_add, mul_one] using hp
  intro t
  rw [he, eval_comp, eval_mul, eval_C, eval_X]

/-- Differences at integer times are powers of the displacement. -/
theorem return_diff (hc : ∀ n : ℕ, f ((n : ℝ) + 1) = R (f n)) (k n : ℕ) :
    Δ_[(1 : ℝ)]^[k] f (n : ℝ) = ((R - 1) ^ k) (f n) := by
  induction k generalizing n with
  | zero => rw [iterate_zero_apply, pow_zero, one_apply_eq_self]
  | succ k ih =>
    rw [iterate_succ_apply', fwdDiff, ← Nat.cast_succ, ih, ih, Nat.cast_succ, hc,
      ← map_sub, pow_succ, mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self]

variable [FiniteDimensional ℝ E]

/-- A polynomial orbit of a return map starts in its generalized one-space. -/
theorem mem_fittingKernel (hf : PolynomialCurve d f)
    (hc : ∀ n : ℕ, f ((n : ℝ) + 1) = R (f n)) : f 0 ∈ fittingKernel R := by
  apply Module.End.ker_pow_le_ker_pow_finrank (R - 1) (d + 1)
  have h := return_diff hc (d + 1) 0
  rw [hf.diff_zero, Pi.zero_apply, Nat.cast_zero] at h
  exact h.symm

/-- The Newton formula identifies a polynomial curve at every real time
from the return law at the nonnegative integers. -/
theorem extend_return (hf : PolynomialCurve d f)
    (hc : ∀ n : ℕ, f ((n : ℝ) + 1) = R (f n)) :
    f = fun t ↦ unipotentPower R t (f 0) := by
  have hz : ((R - 1) ^ Module.finrank ℝ E) (f 0) = 0 := hf.mem_fittingKernel hc
  apply hf.ext_nat (polynomial_unipotentPower R (f 0))
  intro n
  have h := shift_eq_sum_fwdDiff_iter (1 : ℝ) f n 0
  have hi (k : ℕ) : Δ_[(1 : ℝ)]^[k] f 0 = ((R - 1) ^ k) (f 0) := by
    simpa only [Nat.cast_zero] using return_diff hc k 0
  simp only [nsmul_eq_mul, mul_one, zero_add, hi] at h
  rw [h]
  simp only [unipotentPower, LinearMap.sum_apply, LinearMap.smul_apply,
    ← Nat.cast_choose_eq_descPochhammer_div, Nat.cast_smul_eq_nsmul]
  apply sum_congr_of_eq_on_inter
  · intro i _ hi'
    have hle := le_of_not_gt (mt mem_range.mpr hi')
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [add_comm, pow_add, mul_apply_eq_comp, hz, map_zero, smul_zero]
  · intro i _ hi'
    have hle := le_of_not_gt (mt mem_range.mpr hi')
    rw [Nat.choose_eq_zero_of_lt hle, zero_smul]
  · intros
    rfl

end PolynomialCurve

section Orbits

variable {N : Type*} {U : ℝ → N → N} {F : N → E}
    {R : Module.End ℝ E} {q : ℝ}

/-- The span of the values is invariant under the linear return. -/
theorem return_span_invariant (hR : ∀ z, F (U q z) = R (F z)) :
    ∀ x ∈ Submodule.span ℝ (Set.range F), R x ∈ Submodule.span ℝ (Set.range F) := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨z, rfl⟩ := hx
    exact Submodule.subset_span ⟨U q z, hR z⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx

/-- Restricting to an invariant subspace of the generalized one-space
gives a genuinely unipotent endomorphism. -/
theorem nilpotent_restrict_sub_one {V : Submodule ℝ E} (hV : ∀ x ∈ V, R x ∈ V)
    (h : V ≤ fittingKernel R) : IsNilpotent (R.restrict hV - 1) := by
  have he (x : V) (n : ℕ) :
      (((R.restrict hV - 1) ^ n) x : E) = ((R - 1) ^ n) (x : E) := by
    induction n with
    | zero => simp only [pow_zero, one_apply_eq_self]
    | succ n ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
        LinearMap.sub_apply, LinearMap.sub_apply, one_apply_eq_self, one_apply_eq_self]
      change R (((R.restrict hV - 1) ^ n) x : E) - (((R.restrict hV - 1) ^ n) x : E) = _
      rw [ih]
  refine ⟨Module.finrank ℝ E, LinearMap.ext (fun x ↦ Subtype.ext ?_)⟩
  rw [he]
  exact h x.property

/-- The conclusion of the extension lemma once each observed orbit is
polynomial. The return operator is unipotent on the span of the observed
values. Its finite binomial formula recovers every real time. -/
theorem polynomial_orbit_extension [FiniteDimensional ℝ E] (h₀ : ∀ z, U 0 z = z)
    (hmul : ∀ s t z, U (s + t) z = U s (U t z)) (hq : q ≠ 0)
    (hR : ∀ z, F (U q z) = R (F z))
    (hp : ∀ z, ∃ d, PolynomialCurve d (fun t ↦ F (U t z))) :
    IsNilpotent (R.restrict (return_span_invariant hR) - 1) ∧
      ∀ z t, F (U t z) = unipotentPower R (t / q) (F z) := by
  have hc (z : N) (n : ℕ) :
      F (U (q * ((n : ℝ) + 1)) z) = R (F (U (q * n) z)) := by
    rw [mul_add, mul_one, add_comm, hmul, hR]
  constructor
  · refine nilpotent_restrict_sub_one _ (Submodule.span_le.mpr ?_)
    rintro _ ⟨z, rfl⟩
    obtain ⟨d, hd⟩ := hp z
    change F z ∈ fittingKernel R
    simpa only [mul_zero, h₀] using (hd.rescale q).mem_fittingKernel (hc z)
  intro z t
  obtain ⟨d, hd⟩ := hp z
  have ht := congrFun ((hd.rescale q).extend_return (hc z)) (t / q)
  simpa only [mul_div_cancel₀ t hq, mul_zero, h₀] using ht

end Orbits

end SmoothDynamics.RankOne
