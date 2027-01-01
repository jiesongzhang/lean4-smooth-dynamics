/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.MovingCosets
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Rescaling a moving coset

For a polynomial representative in a transverse complement, the terms
of largest ratio of time degree to spatial degree survive a simultaneous
rescaling. Distinct surviving monomials have distinct time degrees.
This prevents cancellation in the limiting curve and supplies the
escape required in `stationary_cosets`.
-/

@[expose] public section

open Filter Function Finset Polynomial
open scoped Topology

namespace SmoothDynamics.RankOne

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

namespace CosetRescaling

variable {I : Finset (ℕ × ℕ)} {v : ℕ × ℕ → A} {β : ℝ}

/-- The logarithm of the transverse representative, in two parameters. -/
noncomputable def representative (I : Finset (ℕ × ℕ)) (v : ℕ × ℕ → A) (s t : ℝ) : A :=
  ∑ ij ∈ I, (s ^ ij.1 * t ^ ij.2) • v ij

/-- The maximal slope is positive whenever the representative moves
in time and vanishes at spatial parameter zero. -/
theorem maximal_ratio (hi : ∀ p ∈ I, 0 < p.1) (hj : ∃ p ∈ I, 0 < p.2) :
    ∃ β : ℝ, 0 < β ∧ (∀ p ∈ I, (p.2 : ℝ) ≤ β * p.1) ∧
      ∃ p ∈ I, (p.2 : ℝ) = β * p.1 := by
  obtain ⟨p, hp, hp'⟩ := hj
  let b := fun k : ℕ × ℕ ↦ (k.2 : ℝ) / k.1
  obtain ⟨m, hm, hb⟩ := I.exists_max_image b ⟨p, hp⟩
  have hpos (k) (hk : k ∈ I) : 0 < (k.1 : ℝ) := Nat.cast_pos.mpr (hi k hk)
  refine ⟨b m, lt_of_lt_of_le ?_ (hb p hp), ?_, m, hm, ?_⟩
  · exact div_pos (Nat.cast_pos.mpr hp') (hpos _ hp)
  · exact fun k hk ↦ (div_le_iff₀ (hpos k hk)).mp (hb _ hk)
  · exact (div_mul_cancel₀ _ (hpos _ hm).ne').symm

/-- The surviving monomials as a polynomial in the rescaled time. -/
noncomputable def leading (I : Finset (ℕ × ℕ)) (v : ℕ × ℕ → A) (β t : ℝ) : A :=
  ∑ p ∈ I with (p.2 : ℝ) = β * p.1, (t ^ p.2) • v p

private theorem eval_support (J : Finset (ℕ × ℕ)) (v : ℕ × ℕ → A)
    (ℓ : Module.Dual ℝ A) (t : ℝ) :
    ℓ (∑ p ∈ J, (t ^ p.2) • v p) =
      (∑ p ∈ J, C (ℓ (v p)) * X ^ p.2).eval t := by
  simp only [map_sum, map_smul, smul_eq_mul, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  exact sum_congr rfl fun _ _ ↦ mul_comm _ _

theorem leading_polynomial (I : Finset (ℕ × ℕ)) (v : ℕ × ℕ → A) (β : ℝ) :
    PolynomialCurve (I.sup Prod.snd) (leading I v β) := by
  intro ℓ
  let J := I.filter (fun p ↦ (p.2 : ℝ) = β * p.1)
  refine ⟨∑ p ∈ J, C (ℓ (v p)) * X ^ p.2, ?_, eval_support J v ℓ⟩
  apply natDegree_sum_le_of_forall_le
  intro p hp
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_X_pow]
  exact Finset.le_sup (f := Prod.snd) (mem_filter.mp hp).1

theorem leading_zero (v : ℕ × ℕ → A) (hb : 0 < β) (hi : ∀ p ∈ I, 0 < p.1) :
    leading I v β 0 = 0 := by
  apply sum_eq_zero
  intro p hp
  obtain ⟨hp, he⟩ := mem_filter.mp hp
  have hpos : 0 < (p.2 : ℝ) := he.symm ▸ mul_pos hb (Nat.cast_pos.mpr (hi p hp))
  rw [zero_pow (Nat.cast_pos.mp hpos).ne', zero_smul]

/-- A nonzero top coefficient cannot cancel against the others, since the
second exponent determines the first at a fixed positive ratio. -/
theorem leading_nonzero (hb : 0 < β) (hv : ∀ p ∈ I, v p ≠ 0)
    (hmax : ∃ p ∈ I, (p.2 : ℝ) = β * p.1) :
    ∃ t, leading I v β t ≠ 0 := by
  obtain ⟨p, hp, he⟩ := hmax
  let J := I.filter (fun k ↦ (k.2 : ℝ) = β * k.1)
  by_contra! hz
  apply hv p hp
  rw [← Module.forall_dual_apply_eq_zero_iff ℝ]
  intro ℓ
  have hpoly : ∑ k ∈ J, C (ℓ (v k)) * X ^ k.2 = 0 := by
    apply Polynomial.funext
    intro t
    rw [← eval_support, show (∑ k ∈ J, t ^ k.2 • v k) = 0 from hz t, map_zero, eval_zero]
  have h := congrArg (fun f : ℝ[X] ↦ f.coeff p.2) hpoly
  simp only [finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at h
  rw [sum_eq_single_of_mem p (show p ∈ J from mem_filter.mpr ⟨hp, he⟩), ite_eq_left rfl] at h
  · exact h
  intro k hk hkp
  apply ite_eq_right
  intro heq
  have hmul : β * k.1 = β * p.1 := by rw [← (mem_filter.mp hk).2, ← he, heq]
  exact hkp (Prod.ext (Nat.cast_injective (mul_left_cancel₀ hb.ne' hmul)) heq.symm)

/-- Weighted scaling suppresses all monomials strictly below the maximal
ratio, including when the rescaled time varies with the mesh. -/
theorem tendsto_representative (v : ℕ × ℕ → A)
    (hb : ∀ p ∈ I, (p.2 : ℝ) ≤ β * p.1)
    {T u : ℕ → ℝ} (hT : Tendsto T atTop atTop) (hp : ∀ n, 0 < T n)
    {t : ℝ} (hu : Tendsto u atTop (𝓝 t)) :
    Tendsto (fun n ↦ representative I v ((T n) ^ (-β)) (T n * u n)) atTop
      (𝓝 (leading I v β t)) := by
  simp only [representative, leading, sum_filter]
  apply tendsto_finsetSum
  intro p h
  let a := β * p.1 - p.2
  have he (n : ℕ) : (T n ^ (-β)) ^ p.1 * (T n * u n) ^ p.2 =
      T n ^ (-a) * u n ^ p.2 := by
    rw [mul_pow, ← mul_assoc, ← Real.rpow_mul_natCast (hp n).le,
      ← Real.rpow_natCast (T n) p.2, ← Real.rpow_add (hp n)]
    congr 2
    dsimp only [a]
    ring
  simp only [he]
  rcases (hb p h).eq_or_lt with h' | h'
  · have ha : a = 0 := sub_eq_zero.mpr h'.symm
    simp only [ha, neg_zero, Real.rpow_zero, one_mul, ite_eq_left h']
    exact (hu.pow p.2).smul_const _
  · have hlim : Tendsto (fun n ↦ T n ^ (-a)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (sub_pos.mpr h')).comp hT
    rw [ite_eq_right h'.ne]
    simpa only [zero_mul, zero_smul] using (hlim.mul (hu.pow p.2)).smul_const (v p)

variable {N : Type*} [Group N] [TopologicalSpace N] {U : ℝ → N → N} {L : Subgroup N}
    {log : N → A} {exp : A → N}

/-- A right correction polynomial in time, written before applying the
flow, gives representatives on every return mesh. -/
theorem of_representative (hexp : Continuous exp) (hb : ∀ p ∈ I, (p.2 : ℝ) ≤ β * p.1)
    {z : ℝ → N} {c : ℝ → ℝ → N} {d : ℕ} (hc : ∀ s t, c s t ∈ L)
    (hpoly : ∀ s, PolynomialCurve d (log ∘ c s))
    (hfac : ∀ s t, exp (representative I v s t) = U t (z s * c s t))
    (q : ℝ) (hq : 0 < q) : CosetRescaling U log L (exp ∘ leading I v β) q := by
  let T := fun n : ℕ ↦ q * ((n : ℝ) + 1)
  let s := fun n ↦ T n ^ (-β)
  have hT : Tendsto T atTop atTop :=
    (show Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop from
      tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).const_mul_atTop hq
  refine ⟨z ∘ s, fun n j ↦ c (s n) (q * j), d, fun _ _ ↦ hc _ _, ?_, ?_⟩
  · exact fun n ↦ (hpoly (s n)).rescale q
  intro j t hj
  have hlim := tendsto_representative v hb hT (fun n ↦ by dsimp only [T]; positivity) hj
  have he (n : ℕ) : T n * returnMesh n (j n) = q * j n := by
    rw [returnMesh, show T n = q * ((n : ℝ) + 1) from rfl, mul_assoc,
      mul_div_cancel₀ _ (by positivity)]
  simpa only [comp_def, he, hfac, s] using (hexp.tendsto _).comp hlim

omit [TopologicalSpace N] in
/-- If the original coset varies, the transverse representative must
involve the time variable. Since the correction is on the right, no
normality is needed. -/
theorem time_degree_pos (h₀ : ∀ x, U 0 x = x)
    (hmul : ∀ t x y, U t (x * y) = U t x * U t y)
    (hL : ∀ t x, x ∈ L → U t x ∈ L)
    {z : ℝ → N} {c : ℝ → ℝ → N} (hc : ∀ s t, c s t ∈ L)
    (hfac : ∀ s t, exp (representative I v s t) = U t (z s * c s t))
    {t : ℝ} (hmoves : (z 1)⁻¹ * U t (z 1) ∉ L) : ∃ p ∈ I, 0 < p.2 := by
  by_contra! hj
  have he : representative I v 1 t = representative I v 1 0 := by
    apply sum_congr rfl
    intro p hp
    rw [Nat.eq_zero_of_le_zero (hj p hp), pow_zero, pow_zero]
  have h := congrArg exp he
  rw [hfac, hfac, h₀, hmul] at h
  apply hmoves
  have hx : (z 1)⁻¹ * U t (z 1) = c 1 0 * (U t (c 1 t))⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, mul_assoc, h, inv_mul_cancel_left]
  rw [hx]
  exact L.mul_mem (hc _ _) (L.inv_mem (hL _ _ (hc _ _)))

end CosetRescaling

open CosetRescaling

variable {N : Type*} [Group N] [TopologicalSpace N] {U : ℝ → N → N} {L : Subgroup N}
    {log : N → A} {exp : A → N}

/-- Input from a polynomial factorization along the lower central series.
The transverse polynomial has no constant term in the spatial variable.
We record its nonzero coefficients and the corrected subgroup factor
before applying the flow. -/
def PolynomialCosetFactorization (U : ℝ → N → N) (log : N → A) (exp : A → N)
    (L : Subgroup N) (x : N) : Prop :=
  ∃ (I : Finset (ℕ × ℕ)) (v : ℕ × ℕ → A) (W : Submodule ℝ A)
    (z : ℝ → N) (c : ℝ → ℝ → N) (d : ℕ),
    (∀ a ∈ W, exp a ∈ L → a = 0) ∧ (∀ p ∈ I, v p ∈ W) ∧
    (∀ p ∈ I, v p ≠ 0) ∧ (∀ p ∈ I, 0 < p.1) ∧ z 1 = x ∧
    (∀ s t, c s t ∈ L) ∧ (∀ s, PolynomialCurve d (log ∘ c s)) ∧
    ∀ s t, exp (representative I v s t) = U t (z s * c s t)

/-- Derive the common escaping curve from polynomial transverse
factorizations. The curve works simultaneously for all return times. -/
theorem moving_coset_escape (hexp : Continuous exp) (he : exp 0 = 1)
    (hlog : LeftInverse log exp) (h₀ : ∀ x, U 0 x = x)
    (hmul : ∀ t x y, U t (x * y) = U t x * U t y)
    (hL : ∀ t x, x ∈ L → U t x ∈ L)
    (hfac : ∀ x, PolynomialCosetFactorization U log exp L x) :
    MovingCosetEscape U log L := by
  intro x t ht
  obtain ⟨I, v, W, z, c, d, hw, hv, hne, hi, hx, hc, hp, hf⟩ := hfac x
  rw [← hx] at ht
  obtain ⟨β, hb, hmax, htop⟩ :=
    maximal_ratio hi (time_degree_pos h₀ hmul hL hc hf ht)
  refine ⟨exp ∘ leading I v β, ?_, ?_, ?_, of_representative hexp hmax hc hp hf⟩
  · rw [comp_apply, leading_zero v hb hi, he]
  · have heq : log ∘ (exp ∘ leading I v β) = leading I v β := funext fun _ ↦ hlog _
    rw [heq]
    exact ⟨_, leading_polynomial I v β⟩
  · obtain ⟨s, hs⟩ := leading_nonzero hb hne htop
    refine ⟨s, fun h ↦ hs (hw _ ?_ h)⟩
    exact W.sum_mem fun p hpi ↦ W.smul_mem _ (hv p (mem_filter.mp hpi).1)


/-- The polynomial extension argument from the geometric inputs. The
logarithmic factorization is used to exclude moving cosets. The return
law for each member of the family then extends to every real time. -/
theorem polynomial_extension_of_factorization
    {ι : Type*} {V : ι → Type*} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, NormedSpace ℝ (V i)] [∀ i, FiniteDimensional ℝ (V i)]
    {F : ∀ i, N → V i} {R : ∀ i, V i ≃ₗ[ℝ] V i} {q : ι → ℝ}
    (hexp : Continuous exp) (he : exp 0 = 1)
    (hlog : LeftInverse log exp) (h₀ : ∀ x, U 0 x = x)
    (hmul : ∀ t x y, U t (x * y) = U t x * U t y)
    (hadd : ∀ s t z, U (s + t) z = U s (U t z))
    (hL : ∀ t x, x ∈ L → U t x ∈ L)
    (hfac : ∀ x, PolynomialCosetFactorization U log exp L x)
    (hd : ∀ z, ∃ k, PolynomialCurve k (fun t ↦ log (z⁻¹ * U t z)))
    (hq : ∀ i, 0 < q i) (hR : ∀ i z, F i (U (q i) z) = R i (F i z))
    (hF : ∀ i, Continuous (F i)) (hp : ∀ i, PolynomialAlong log L (F i))
    (htranslate : ∀ γ : ℝ → N, γ 0 = 1 → (∃ k, PolynomialCurve k (log ∘ γ)) →
      (∀ i, ∃ d, PolynomialCurve d (F i ∘ γ)) →
      ∀ i z, ∃ d, PolynomialCurve d (fun t ↦ F i (z * γ t)))
    (hdetect : ∀ γ : ℝ → N, γ 0 = 1 → (∃ k, PolynomialCurve k (log ∘ γ)) →
      (∀ i z, ∃ d, PolynomialCurve d (fun t ↦ F i (z * γ t))) → ∀ t, γ t ∈ L) :
    (∀ z t, z⁻¹ * U t z ∈ L) ∧
    ∀ i, IsNilpotent ((R i).toLinearMap.restrict
      (return_span_invariant (R := (R i).toLinearMap) (hR i)) - 1) ∧
      ∀ z t, F i (U t z) = unipotentPower (R i).toLinearMap (t / q i) (F i z) := by
  have hescape := moving_coset_escape hexp he hlog h₀ hmul hL hfac
  have hs := stationary_cosets h₀ hadd hq hR hF hp htranslate hdetect hescape
  exact ⟨hs, fun i ↦ polynomial_extension_of_cosets h₀ hadd (hq i).ne' (hR i) (hp i) hs hd⟩

end SmoothDynamics.RankOne
