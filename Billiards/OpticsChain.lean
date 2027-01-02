module

public import Billiards.Optics

@[expose] public section

/-!
# Solving the Jacobi equations and exponential localization

The same integer lattice carries the finite mirror chain, either half-chain,
and the full alternating chain. At an endpoint its exterior link is cut.
Coordinates outside the relevant chain have no effect on the equations in it.
The sup-norm bounds are stated pointwise, so completeness of the ambient
inner product space suffices. In particular no compactness argument is needed.
-/

noncomputable section

open Filter Topology

namespace Billiards.Optics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A cut link points to a prescribed endpoint instead of another mirror. -/
structure Site (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  row : Row E
  usePrev : Bool
  useNext : Bool

def pick (b : Bool) (x : E) : E := if b then x else 0

omit [InnerProductSpace ℝ E] in
theorem pick_bound (b : Bool) {x : E} (hx : ‖x‖ ≤ 1) : ‖pick b x‖ ≤ 1 := by
  cases b <;> simp [pick, hx]

omit [InnerProductSpace ℝ E] in
theorem pick_diff (b : Bool) {x y : E} {r : ℝ} (h : ‖x - y‖ ≤ r) :
    ‖pick b x - pick b y‖ ≤ r := by
  have hr : 0 ≤ r := (norm_nonneg _).trans h
  cases b <;> simp [pick, h, hr]

/-- A simultaneous update, without any order of traversal of the lattice. -/
def sweep (S : ℤ → Site E) (ρ : ℝ) (x : ℤ → E) (i : ℤ) : E :=
  (S i).row.update ρ (x i) (pick (S i).usePrev (x (i-1))) (pick (S i).useNext (x (i+1)))

def Solves (S : ℤ → Site E) (ρ : ℝ) (x : ℤ → E) : Prop :=
  ∀ i, x i = sweep S ρ x i

/-- Uniform tail bound after k steps from any two unit-ball arrays. -/
def tail (k : ℕ) : ℝ := 2 * ((1:ℝ)/2)^k

theorem tail_next (k : ℕ) : tail (k+1) = tail k / 2 := by
  simp only [tail, pow_succ]
  ring

theorem tail_tendsto : Tendsto tail atTop (𝓝 0) := by
  have hc : Tendsto (fun _ : ℕ => (2:ℝ)) atTop (𝓝 2) := tendsto_const_nhds
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  change Tendsto (fun n : ℕ => 2 * ((1:ℝ)/2)^n) atTop (𝓝 0)
  simpa only [mul_zero] using hc.mul hp

variable {S T : ℤ → Site E} {ρ : ℝ} {x y : ℤ → E}

theorem sweep_bound (S : ℤ → Site E) (ρ : ℝ) (x : ℤ → E) (i : ℤ) :
    ‖sweep S ρ x i‖ ≤ 1 := norm_dir_le _

theorem Solves.bound (hx : Solves S ρ x) (i : ℤ) : ‖x i‖ ≤ 1 := by
  rw [hx i]
  exact sweep_bound S ρ x i

theorem Solves.unit (hx : Solves S ρ x) (hr : |ρ| ≤ (1:ℝ)/1024) (i : ℤ) :
    ‖x i‖ = 1 := by
  rw [hx i]
  exact (S i).row.update_unit hr (hx.bound i)
    (pick_bound _ (hx.bound _)) (pick_bound _ (hx.bound _))

theorem sweep_contract (hr : |ρ| ≤ (1:ℝ)/1024)
    (hx : ∀ i, ‖x i‖ ≤ 1) {i : ℤ} (h : S i = T i) {r : ℝ}
    (h₁ : ‖x i - y i‖ ≤ r) (h₂ : ‖x (i-1) - y (i-1)‖ ≤ r)
    (h₃ : ‖x (i+1) - y (i+1)‖ ≤ r) :
    ‖sweep S ρ x i - sweep T ρ y i‖ ≤ r/2 := by
  unfold sweep
  rw [← h]
  exact (S i).row.contract hr (hx i) (pick_bound _ (hx _)) (pick_bound _ (hx _))
    h₁ (pick_diff _ h₂) (pick_diff _ h₃)

/-- Agreement on the open radius-k interval suffices, including for k=0.
The result compares true solutions even if both rows outside that interval
and the links of the two systems differ arbitrarily. -/
theorem Solves.localization (hx : Solves S ρ x) (hy : Solves T ρ y)
    (hr : |ρ| ≤ (1:ℝ)/1024) (i : ℤ) (k : ℕ)
    (h : ∀ j : ℤ, i - k < j → j < i + k → S j = T j) :
    ‖x i - y i‖ ≤ tail k := by
  induction k generalizing i with
  | zero =>
    rw [tail, pow_zero, mul_one]
    linarith [norm_sub_le (x i) (y i), hx.bound i, hy.bound i]
  | succ k ih =>
    rw [hx i, hy i, tail_next]
    apply sweep_contract hr hx.bound (h i (by omega) (by omega))
    · exact ih i (fun j _ _ => h j (by omega) (by omega))
    · exact ih (i-1) (fun j _ _ => h j (by omega) (by omega))
    · exact ih (i+1) (fun j _ _ => h j (by omega) (by omega))

theorem Solves.unique (hx : Solves S ρ x) (hy : Solves S ρ y)
    (hr : |ρ| ≤ (1:ℝ)/1024) : x = y := by
  funext i
  have hc : Tendsto (fun _ : ℕ => ‖x i - y i‖) atTop (𝓝 ‖x i - y i‖) :=
    tendsto_const_nhds
  have hz : ‖x i - y i‖ ≤ 0 :=
    le_of_tendsto_of_tendsto' hc tail_tendsto
      (fun k => hx.localization hy hr i k (fun _ _ _ => rfl))
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hz (norm_nonneg _)))

theorem Solves.shift (hx : Solves S ρ x) (d : ℤ) :
    Solves (fun i => S (i+d)) ρ (fun i => x (i+d)) := by
  intro i
  simpa only [sweep, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hx (i+d)

/-- Start Jacobi iteration at the unperturbed centers. -/
def approx (S : ℤ → Site E) (ρ : ℝ) : ℕ → ℤ → E
  | 0 => fun _ => 0
  | k+1 => sweep S ρ (approx S ρ k)

theorem approx_bound (S : ℤ → Site E) (ρ : ℝ) (n : ℕ) (i : ℤ) :
    ‖approx S ρ n i‖ ≤ 1 := by
  cases n with
  | zero => simp [approx]
  | succ n => exact sweep_bound S ρ (approx S ρ n) i

theorem approx_difference (S : ℤ → Site E) (hr : |ρ| ≤ (1:ℝ)/1024)
    (i : ℤ) (p n m : ℕ) (hn : p ≤ n) (hm : p ≤ m) :
    ‖approx S ρ n i - approx S ρ m i‖ ≤ tail p := by
  induction p generalizing n m i with
  | zero =>
    rw [tail, pow_zero, mul_one]
    linarith [norm_sub_le (approx S ρ n i) (approx S ρ m i),
      approx_bound S ρ n i, approx_bound S ρ m i]
  | succ p ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases m with
      | zero => omega
      | succ m =>
        rw [approx, approx, tail_next]
        exact sweep_contract hr (approx_bound S ρ n) rfl
          (ih i n m (by omega) (by omega)) (ih (i-1) n m (by omega) (by omega))
          (ih (i+1) n m (by omega) (by omega))

theorem approx_cauchy (S : ℤ → Site E) (hr : |ρ| ≤ (1:ℝ)/1024) (i : ℤ) :
    CauchySeq (fun k => approx S ρ k i) := by
  apply cauchySeq_of_le_tendsto_0 tail _ tail_tendsto
  intro n m p hn hm
  rw [dist_eq_norm]
  exact approx_difference S hr i p n m hn hm

variable [CompleteSpace E]

/-- Existence, uniqueness and a certified error bound independent of the
number of mirrors. The proof takes one limit per coordinate. -/
theorem exists_solution (S : ℤ → Site E) (hr : |ρ| ≤ (1:ℝ)/1024) :
    ∃ x : ℤ → E, Solves S ρ x ∧ (∀ n i, ‖approx S ρ n i - x i‖ ≤ tail n) ∧
      ∀ y : ℤ → E, Solves S ρ y → y = x := by
  have hl : ∀ i, ∃ u : E, Tendsto (fun k => approx S ρ k i) atTop (𝓝 u) :=
    fun i => cauchySeq_tendsto_of_complete (approx_cauchy S hr i)
  choose X hX using hl
  have he : ∀ n i, ‖approx S ρ n i - X i‖ ≤ tail n := by
    intro n i
    have hc : Tendsto (fun _ : ℕ => approx S ρ n i) atTop (𝓝 (approx S ρ n i)) :=
      tendsto_const_nhds
    apply le_of_tendsto (hc.sub (hX i)).norm
    exact eventually_atTop.2 ⟨n, fun m hm => approx_difference S hr i n n m le_rfl hm⟩
  have hsol : Solves S ρ X := by
    intro i
    have hb (n : ℕ) : ‖X i - sweep S ρ X i‖ ≤ tail n := by
      have ht : ‖approx S ρ (n+1) i - sweep S ρ X i‖ ≤ tail n / 2 :=
        sweep_contract hr (approx_bound S ρ n) rfl (he n i) (he n (i-1)) (he n (i+1))
      have hu := he (n+1) i
      rw [tail_next, norm_sub_rev] at hu
      have hm := norm_sub_le_norm_sub_add_norm_sub (X i) (approx S ρ (n+1) i)
        (sweep S ρ X i)
      linarith
    have hc : Tendsto (fun _ : ℕ => ‖X i - sweep S ρ X i‖) atTop
        (𝓝 ‖X i - sweep S ρ X i‖) := tendsto_const_nhds
    have hz := le_of_tendsto_of_tendsto' hc tail_tendsto hb
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hz (norm_nonneg _)))
  exact ⟨X, hsol, he, fun _ h => h.unique hsol hr⟩

/-- The canonical solved array. -/
def normals (S : ℤ → Site E) (hr : |ρ| ≤ (1:ℝ)/1024) : ℤ → E :=
  Classical.choose (exists_solution S hr)

theorem normals_solve (S : ℤ → Site E) (hr : |ρ| ≤ (1:ℝ)/1024) :
    Solves S ρ (normals S hr) :=
  (Classical.choose_spec (exists_solution S hr)).1

theorem normals_error (S : ℤ → Site E) (hr : |ρ| ≤ (1:ℝ)/1024) (k : ℕ) (i : ℤ) :
    ‖approx S ρ k i - normals S hr i‖ ≤ tail k :=
  (Classical.choose_spec (exists_solution S hr)).2.1 k i

end Billiards.Optics
