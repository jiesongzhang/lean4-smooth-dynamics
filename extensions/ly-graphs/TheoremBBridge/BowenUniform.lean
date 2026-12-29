import TheoremBBridge.BowenDimension

/-!
# Local geometric tests for the two-sided orbit criterion

Both the one-step alternative and the bracket test use ordinary metric
conditions. The former requires no choice of plaques. For the latter we
require only existence of the intersection point, without regularity
or uniqueness of the bracket map. The rates may differ in the two
directions.
-/

open MeasureTheory Filter Metric Set
open SmoothDynamics.GrowthTransport SmoothDynamics.Subordinate
open scoped Topology

namespace InvariantGraphs.Bowen

variable {X : Type} [MetricSpace X] {T : X ≃ X} {f : X → X}
    {a b ε δ C ρ σ : ℝ} {x y z : X}

/-- A one-step Lipschitz bound on close pairs. -/
def LocalBound (f : X → X) (ε a : ℝ) : Prop :=
  ∀ x y, dist x y < ε → dist (f x) (f y) ≤ Real.exp a * dist x y

/-- Diameter control in the usual uniform formulation. -/
def DiameterBound (T : X ≃ X) (ε C a b : ℝ) : Prop :=
  ∀ (n m : ℕ) (x y : X), (∀ i ≤ n, dist (T^[i] x) (T^[i] y) < ε) →
    (∀ i ≤ m, dist (T.symm^[i] x) (T.symm^[i] y) < ε) →
    dist x y < C * max (Real.exp (-a) ^ n) (Real.exp (-b) ^ m)

/-- A bound for all iterates follows from a one-step bound *inside* the
comparison neighbourhood. No global Lipschitz constant is required. -/
theorem LocalBound.inner (hf : LocalBound f ε a) (hε : 0 < ε) (ha : 0 < a)
    (S : Set X) (x : X) : Inner f S x a := by
  let ρ := Real.exp (-a)
  have hρ : 0 < ρ := Real.exp_pos _
  have hlt : ρ < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha)
  have hstep (x y : X) (hd : dist x y < ε) : ρ * dist (f x) (f y) ≤ dist x y := by
    refine (mul_le_mul_of_nonneg_left (hf x y hd) hρ.le).trans_eq ?_
    rw [← mul_assoc, show ρ = Real.exp (-a) from rfl, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, one_mul]
  refine ⟨fun n => min ε 1 * ρ ^ n, ?_, Eventually.of_forall ?_⟩
  · simpa only [zero_add, ρ, Real.log_exp] using
      (hasRate_const (lt_min hε zero_lt_one)).mul (SingleRate.pow_rate hρ)
  intro n y _ hy i hi
  have hsmall (j : ℕ) (hj : j ≤ n) : min ε 1 * ρ ^ n ≤ ρ ^ j :=
    (mul_le_of_le_one_left (pow_nonneg hρ.le n) (min_le_right _ _)).trans
      (pow_le_pow_of_le_one hρ.le hlt.le hj)
  refine (mul_le_mul_of_nonneg_left (hsmall i hi) dist_nonneg).trans ?_
  induction i with
  | zero => simp
  | succ i ih =>
    have hi' := Nat.le_of_succ_le hi
    have hh := ih hi'
    have hd : dist (f^[i] x) (f^[i] y) < ε := by
      apply lt_of_mul_lt_mul_right _ (pow_nonneg hρ.le i)
      exact hh.trans_lt (hy.trans_le (mul_le_mul (min_le_left _ _)
        (pow_le_pow_of_le_one hρ.le hlt.le hi') (pow_nonneg hρ.le _) hε.le))
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ',
      ← mul_assoc, mul_comm _ ρ]
    exact (mul_le_mul_of_nonneg_right (hstep _ _ hd) (pow_nonneg hρ.le _)).trans hh

theorem DiameterBound.outer (h : DiameterBound T ε C a b) (hC : 0 < C)
    (S : Set X) (x : X) : Outer T S x a b ε := by
  have rate (t : ℝ) : HasRate (fun n : ℕ => C * Real.exp (-t) ^ n) (-t) := by
    simpa only [zero_add, Real.log_exp] using
      (hasRate_const hC).mul (SingleRate.pow_rate (Real.exp_pos (-t)))
  refine ⟨_, _, rate a, rate b, 0, fun n _ m _ y _ hf hb => ?_⟩
  rw [← mul_max_of_nonneg _ _ hC.le]
  exact h n m x y hf hb

/-- This test directly yields the metric criterion for every measure. -/
theorem Bounds.of_uniform [MeasurableSpace X] (μ : Measure X)
    (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε) (hδ : 0 < δ) (hC : 0 < C)
    (hf : LocalBound T δ a) (hi : LocalBound T.symm δ b) (hd : DiameterBound T ε C a b) :
    Bounds μ T univ a b ε :=
  ⟨ha, hb, hε, ae_of_all _ mem_univ,
    ae_of_all _ (hf.inner hδ ha univ), ae_of_all _ (hi.inner hδ hb univ),
    ae_of_all _ (hd.outer hC univ)⟩

/-- Every close pair expands in at least one time direction. -/
def Alternative (T : X ≃ X) (ε ρ σ : ℝ) : Prop :=
  ∀ x y, dist x y < ε →
    dist x y ≤ ρ * dist (T x) (T y) ∨ dist x y ≤ σ * dist (T.symm x) (T.symm y)

theorem Alternative.symm (h : Alternative T ε ρ σ) : Alternative T.symm ε σ ρ :=
  fun x y hxy => (h x y hxy).symm

/-- Once expanding, the forward direction cannot switch while the two
orbits remain close. -/
theorem Alternative.forward (h : Alternative T ε ρ σ)
    (hρ : 0 < ρ) (hρ' : ρ < 1) (hσ : σ < 1)
    (hxy : dist x y ≤ ρ * dist (T x) (T y)) (n : ℕ)
    (hc : ∀ i ≤ n, dist (T^[i] x) (T^[i] y) < ε) :
    dist x y < ε * ρ ^ n := by
  induction n generalizing x y with
  | zero => simpa using hc 0 le_rfl
  | succ n ih =>
    have hn (i : ℕ) (hi : i ≤ n) : dist (T^[i] (T x)) (T^[i] (T y)) < ε :=
      hc (i+1) (Nat.succ_le_succ hi)
    have hstep : dist (T x) (T y) ≤ ρ * dist (T (T x)) (T (T y)) := by
      by_cases he : x = y
      · simp [he]
      refine (h (T x) (T y) (hn 0 (Nat.zero_le _))).resolve_right fun hback => ?_
      rw [T.symm_apply_apply, T.symm_apply_apply] at hback
      have hle := (mul_le_of_le_one_left (dist_nonneg (x := T x) (y := T y)) hρ'.le)
      exact (hxy.trans hle).not_gt (hback.trans_lt
        (mul_lt_of_lt_one_left (dist_pos.mpr he) hσ))
    rw [pow_succ, ← mul_assoc, mul_comm _ ρ]
    exact hxy.trans_lt (mul_lt_mul_of_pos_left (ih hstep hn) hρ)

theorem Alternative.diameter (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε)
    (h : Alternative T ε (Real.exp (-a)) (Real.exp (-b))) : DiameterBound T ε ε a b := by
  intro n m x y hf hb'
  have hu := Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha)
  have hv := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hb)
  rcases h _ _ (hf 0 (Nat.zero_le _)) with h₁ | h₂
  · exact (h.forward (Real.exp_pos _) hu hv h₁ n hf).trans_le
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hε.le)
  · exact (h.symm.forward (Real.exp_pos _) hv hu h₂ m hb').trans_le
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hε.le)

/-- One-step data suffice in an adapted metric. -/
theorem Bounds.of_alternative [MeasurableSpace X] (μ : Measure X)
    (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε)
    (hf : LocalBound T ε a) (hi : LocalBound T.symm ε b)
    (h : Alternative T ε (Real.exp (-a)) (Real.exp (-b))) :
    Bounds μ T univ a b ε :=
  .of_uniform μ ha hb hε hε hε hf hi (h.diameter ha hb hε)

/-- Pairs shadowing the whole past contract in the backward direction
at a common exponential rate. A uniform prefactor is allowed. -/
def PastBound (T : X ≃ X) (δ C a : ℝ) : Prop :=
  ∀ x y, (∀ i : ℕ, dist (T.symm^[i] x) (T.symm^[i] y) < δ) →
    ∀ n : ℕ, dist (T.symm^[n] x) (T.symm^[n] y) < C * Real.exp (-a) ^ n

theorem pastBound_of_contractsPast (h : ContractsPast T δ (Real.exp (-a))) :
    PastBound T δ δ a := by
  intro x y hxy n
  exact (h _ _ hxy n).trans_lt (mul_lt_mul_of_pos_right (hxy 0) (pow_pos (Real.exp_pos _) _))

/-- Intersect a local unstable plaque of x with a local stable plaque of y.
The closeness threshold need not be the plaque scale. -/
def Brackets (T : X ≃ X) (ε δ : ℝ) : Prop :=
  ∀ x y, dist x y < ε → ∃ z : X,
    (∀ i : ℕ, dist (T.symm^[i] x) (T.symm^[i] z) < δ) ∧
    (∀ i : ℕ, dist (T^[i] y) (T^[i] z) < δ)

private theorem across (h : PastBound T δ C a) (n : ℕ)
    (h₁ : ∀ i : ℕ, dist (T.symm^[i] x) (T.symm^[i] z) < δ / 2)
    (h₂ : ∀ i ≤ n, dist (T^[i] x) (T^[i] z) < δ) :
    dist x z < C * Real.exp (-a) ^ n := by
  have hleft : Function.LeftInverse T.symm T := T.symm_apply_apply
  have hs (i : ℕ) : dist (T.symm^[i] (T^[n] x)) (T.symm^[i] (T^[n] z)) < δ := by
    rcases le_total i n with hi | hi
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
      rw [Function.iterate_add_apply, Function.iterate_add_apply,
        hleft.iterate, hleft.iterate]
      exact h₂ j (Nat.le_add_left _ _)
    · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hi
      rw [hj, add_comm, Function.iterate_add_apply, Function.iterate_add_apply,
        hleft.iterate, hleft.iterate]
      linarith [h₁ j, dist_nonneg (x := T.symm^[j] x) (y := T.symm^[j] z)]
  have hd := h _ _ hs n
  rwa [hleft.iterate, hleft.iterate] at hd

/-- A local product and the one-sided plaque bounds imply the required
two-sided diameter control at the original rates. -/
theorem Brackets.diameter (h : Brackets T ε (δ / 2))
    (hu : PastBound T δ C a) (hs : PastBound T.symm δ C b)
    (hC : 0 < C) (hε : ε ≤ δ / 2) : DiameterBound T ε (2*C) a b := by
  intro n m x y hf hb
  obtain ⟨z, hx, hy⟩ := h x y (hf 0 (Nat.zero_le _))
  have h₁ : dist x z < C * Real.exp (-a) ^ n := by
    apply across hu n hx
    intro i hi
    refine (dist_triangle _ (T^[i] y) _).trans_lt ?_
    linarith [hf i hi, hy i]
  have h₂ : dist y z < C * Real.exp (-b) ^ m := by
    apply across hs m hy
    intro i hi
    refine (dist_triangle_left _ _ (T.symm^[i] x)).trans_lt ?_
    linarith [hb i hi, hx i]
  refine (dist_triangle_right x y z).trans_lt ((add_lt_add h₁ h₂).trans_le ?_)
  rw [mul_assoc, two_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hC.le)
    (mul_le_mul_of_nonneg_left (le_max_right _ _) hC.le)

theorem Bounds.of_product [MeasurableSpace X] (μ : Measure X)
    (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε) (hδ : ε ≤ δ / 2) (hC : 0 < C)
    (hf : LocalBound T ε a) (hi : LocalBound T.symm ε b)
    (hu : PastBound T δ C a) (hs : PastBound T.symm δ C b)
    (h : Brackets T ε (δ / 2)) : Bounds μ T univ a b ε :=
  .of_uniform μ ha hb hε hε (mul_pos zero_lt_two hC) hf hi (h.diameter hu hs hC hδ)

end InvariantGraphs.Bowen
