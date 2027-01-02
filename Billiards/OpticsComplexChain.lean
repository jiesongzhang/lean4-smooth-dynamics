module

public import Billiards.OpticsComplexMap
public import Billiards.OpticsChain

@[expose] public section

/-!
# The complex normal chain

As for the real iteration, locality propagates by one site per step.
Here the ball has radius two. The global solution is defined without
putting any uniform norm on holomorphic functions as an additional input.
-/

noncomputable section

open Filter Topology

namespace Billiards.Optics.CRow

structure Slot where
  base : Inputs
  prevOn : Bool
  nextOn : Bool

abbrev Plan := ℤ → Slot

def Valid (S : Plan) (ρ : ℂ) : Prop := ∀ i, Regular ρ (S i).base

def Bounded (x : ℤ → Point) : Prop := ∀ i, ‖x i‖ ≤ 2

def sweep (S : Plan) (ρ : ℂ) (x : ℤ → Point) (i : ℤ) : Point :=
  step ρ (S i).base (x i) (pick (S i).prevOn (x (i-1))) (pick (S i).nextOn (x (i+1)))

structure Solves (S : Plan) (ρ : ℂ) (x : ℤ → Point) : Prop where
  bound : Bounded x
  eqn : ∀ i, x i = sweep S ρ x i

variable {ρ : ℂ} {S T : Plan} {x y : ℤ → Point}

theorem pick_two (b : Bool) {u : Point} (h : ‖u‖ ≤ 2) : ‖pick b u‖ ≤ 2 := by
  cases b <;> simp [pick,h]

theorem sweep_bound (hr : Valid S ρ) (hx : Bounded x) : Bounded (sweep S ρ x) := by
  intro i
  exact (hr i).bound (hx i) (pick_two _ (hx _)) (pick_two _ (hx _))

theorem sweep_contract (hr : Valid S ρ) (hx : Bounded x) (hy : Bounded y)
    {i : ℤ} (h : S i = T i) {r : ℝ}
    (h₁ : ‖x i - y i‖ ≤ r) (h₂ : ‖x (i-1) - y (i-1)‖ ≤ r)
    (h₃ : ‖x (i+1) - y (i+1)‖ ≤ r) :
    ‖sweep S ρ x i - sweep T ρ y i‖ ≤ r/2 := by
  unfold sweep
  rw [← h]
  exact (hr i).contract (hx i) (pick_two _ (hx _)) (pick_two _ (hx _))
    (hy i) (pick_two _ (hy _)) (pick_two _ (hy _))
    h₁ (pick_diff _ h₂) (pick_diff _ h₃)

def err (n : ℕ) : ℝ := 4*((1:ℝ)/2)^n

theorem err_next (n : ℕ) : err (n+1) = err n / 2 := by
  simp only [err,pow_succ]
  ring

theorem err_tendsto : Tendsto err atTop (𝓝 0) := by
  have h : Tendsto (fun _ : ℕ => (4:ℝ)) atTop (𝓝 4) := tendsto_const_nhds
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  change Tendsto (fun n : ℕ => 4*((1:ℝ)/2)^n) atTop (𝓝 0)
  simpa only [mul_zero] using h.mul hp

/-- Agreement on the open radius-k interval suffices, including for k=0.
The result compares true solutions even if both rows outside that interval
and the links of the two systems differ arbitrarily. -/
theorem Solves.localization (hx : Solves S ρ x) (hy : Solves T ρ y)
    (hr : Valid S ρ) (i : ℤ) (k : ℕ)
    (h : ∀ j : ℤ, i - k < j → j < i + k → S j = T j) :
    ‖x i - y i‖ ≤ err k := by
  induction k generalizing i with
  | zero =>
    rw [err, pow_zero, mul_one]
    linarith [norm_sub_le (x i) (y i), hx.bound i, hy.bound i]
  | succ k ih =>
    rw [hx.eqn i, hy.eqn i, err_next]
    apply sweep_contract hr hx.bound hy.bound (h i (by omega) (by omega))
    · exact ih i (fun j _ _ => h j (by omega) (by omega))
    · exact ih (i-1) (fun j _ _ => h j (by omega) (by omega))
    · exact ih (i+1) (fun j _ _ => h j (by omega) (by omega))

theorem Solves.unique (hx : Solves S ρ x) (hy : Solves S ρ y)
    (hr : Valid S ρ) : x = y := by
  funext i
  have hc : Tendsto (fun _ : ℕ => ‖x i - y i‖) atTop (𝓝 ‖x i - y i‖) :=
    tendsto_const_nhds
  have hz : ‖x i - y i‖ ≤ 0 :=
    le_of_tendsto_of_tendsto' hc err_tendsto
      (fun k => hx.localization hy hr i k (fun _ _ _ => rfl))
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hz (norm_nonneg _)))

theorem Solves.shift (hx : Solves S ρ x) (d : ℤ) :
    Solves (fun i => S (i+d)) ρ (fun i => x (i+d)) := by
  refine ⟨fun i => hx.bound (i+d), ?_⟩
  intro i
  simpa only [sweep, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hx.eqn (i+d)

/-- Start Jacobi iteration at the unperturbed centers. -/
def approx (S : Plan) (ρ : ℂ) : ℕ → ℤ → Point
  | 0 => fun _ => 0
  | k+1 => sweep S ρ (approx S ρ k)

theorem approx_bound (S : Plan) (hr : Valid S ρ) (n : ℕ) : Bounded (approx S ρ n) := by
  induction n with
  | zero => intro i; simp [approx]
  | succ n ih => exact sweep_bound hr ih

theorem approx_difference (S : Plan) (hr : Valid S ρ)
    (i : ℤ) (p n m : ℕ) (hn : p ≤ n) (hm : p ≤ m) :
    ‖approx S ρ n i - approx S ρ m i‖ ≤ err p := by
  induction p generalizing n m i with
  | zero =>
    rw [err, pow_zero, mul_one]
    linarith [norm_sub_le (approx S ρ n i) (approx S ρ m i),
      approx_bound S hr n i, approx_bound S hr m i]
  | succ p ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases m with
      | zero => omega
      | succ m =>
        rw [approx, approx, err_next]
        exact sweep_contract hr (approx_bound S hr n) (approx_bound S hr m) rfl
          (ih i n m (by omega) (by omega)) (ih (i-1) n m (by omega) (by omega))
          (ih (i+1) n m (by omega) (by omega))

theorem approx_cauchy (S : Plan) (hr : Valid S ρ) (i : ℤ) :
    CauchySeq (fun k => approx S ρ k i) := by
  apply cauchySeq_of_le_tendsto_0 err _ err_tendsto
  intro n m p hn hm
  rw [dist_eq_norm]
  exact approx_difference S hr i p n m hn hm

/-- Existence, uniqueness and a certified error bound independent of the
number of mirrors. The proof takes one limit per coordinate. -/
theorem exists_solution (S : Plan) (hr : Valid S ρ) :
    ∃ x : ℤ → Point, Solves S ρ x ∧ (∀ n i, ‖approx S ρ n i - x i‖ ≤ err n) ∧
      ∀ y : ℤ → Point, Solves S ρ y → y = x := by
  have hl : ∀ i, ∃ u : Point, Tendsto (fun k => approx S ρ k i) atTop (𝓝 u) :=
    fun i => cauchySeq_tendsto_of_complete (approx_cauchy S hr i)
  choose X hX using hl
  have he : ∀ n i, ‖approx S ρ n i - X i‖ ≤ err n := by
    intro n i
    have hc : Tendsto (fun _ : ℕ => approx S ρ n i) atTop (𝓝 (approx S ρ n i)) :=
      tendsto_const_nhds
    apply le_of_tendsto (hc.sub (hX i)).norm
    exact eventually_atTop.2 ⟨n, fun m hm => approx_difference S hr i n n m le_rfl hm⟩
  have hbX : Bounded X := fun i => le_of_tendsto' (hX i).norm (fun n => approx_bound S hr n i)
  have hsol : Solves S ρ X := by
    refine ⟨hbX, ?_⟩
    intro i
    have hb (n : ℕ) : ‖X i - sweep S ρ X i‖ ≤ err n := by
      have ht : ‖approx S ρ (n+1) i - sweep S ρ X i‖ ≤ err n / 2 :=
        sweep_contract hr (approx_bound S hr n) hbX rfl (he n i) (he n (i-1)) (he n (i+1))
      have hu := he (n+1) i
      rw [err_next, norm_sub_rev] at hu
      have hm := norm_sub_le_norm_sub_add_norm_sub (X i) (approx S ρ (n+1) i)
        (sweep S ρ X i)
      linarith
    have hc : Tendsto (fun _ : ℕ => ‖X i - sweep S ρ X i‖) atTop
        (𝓝 ‖X i - sweep S ρ X i‖) := tendsto_const_nhds
    have hz := le_of_tendsto_of_tendsto' hc err_tendsto hb
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hz (norm_nonneg _)))
  exact ⟨X, hsol, he, fun _ h => h.unique hsol hr⟩

/-- The equations apply on regular plans. Extending by zero elsewhere
lets us work with globally defined functions of a complex parameter. -/
def normals (S : Plan) (ρ : ℂ) : ℤ → Point := by
  classical
  exact if h : Valid S ρ then Classical.choose (exists_solution S h) else (fun _ => 0)

theorem normals_solve (hr : Valid S ρ) : Solves S ρ (normals S ρ) := by
  classical
  rw [normals, dite_eq_left hr]
  exact (Classical.choose_spec (exists_solution S hr)).1

theorem normals_error (hr : Valid S ρ) (k : ℕ) (i : ℤ) :
    ‖approx S ρ k i - normals S ρ i‖ ≤ err k := by
  classical
  rw [normals, dite_eq_left hr]
  exact (Classical.choose_spec (exists_solution S hr)).2.1 k i

end Billiards.Optics.CRow
