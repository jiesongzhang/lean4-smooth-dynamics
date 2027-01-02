module

public import Billiards.OpticsBeam
public import Billiards.OpticsPicard

@[expose] public section

/-!
# The physical endpoint fields satisfy the Picard hypotheses

We extend the two slope functions by zero off the fixed box. The
Picard solutions used here stay inside this box on the entire interval.
-/

noncomputable section

open Set
open scoped InnerProductSpace

namespace Billiards.Optics

theorem pair_fst (x : Pair) : |x.1| ≤ ‖x‖ := by
  rw [Prod.norm_def, Real.norm_eq_abs]
  exact le_max_left _ _

theorem pair_snd (x : Pair) : |x.2| ≤ ‖x‖ := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact le_max_right _ _

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Frame

variable (f : Frame E)

theorem coord_bound (p y q z : ℝ) :
    ‖f.coord p y - f.coord q z‖ ≤ |p-q| + |y-z| := by
  have ht := add_dist_le (p • f.H) (y • f.V) (q • f.H) (z • f.V)
  rw [← sub_smul, ← sub_smul, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, f.h_unit, f.v_unit, mul_one, mul_one] at ht
  exact ht

theorem coord_left {x y : Pair} (h : box x y) :
    ‖f.coord x.1 y.1 - -f.H‖ ≤ (1:ℝ)/64 := by
  have hu : |x.1 - -1| ≤ (1:ℝ)/128 := (pair_fst (x - centers)).trans h.1
  have hv := (pair_fst y).trans h.2
  have h₀ : f.coord (-1) 0 = -f.H := by simp [coord]
  rw [← h₀]
  have ht := f.coord_bound x.1 y.1 (-1) 0
  rw [sub_zero] at ht
  linarith

theorem coord_right {x y : Pair} (h : box x y) :
    ‖f.coord x.2 y.2 - f.H‖ ≤ (1:ℝ)/64 := by
  have hu : |x.2 - 1| ≤ (1:ℝ)/128 := (pair_snd (x - centers)).trans h.1
  have hv := (pair_snd y).trans h.2
  have h₀ : f.coord 1 0 = f.H := by simp [coord]
  rw [← h₀]
  have ht := f.coord_bound x.2 y.2 1 0
  rw [sub_zero] at ht
  linarith

def points (x y : Pair) (h : box x y) : Ports f :=
  f.ports (f.coord x.1 y.1) (f.coord x.2 y.2) (f.coord_left h) (f.coord_right h)

theorem points_diff {x y u v : Pair} (h : box x y) (k : box u v) :
    (f.points x y h).A.error (f.points u v k).A (f.points x y h).B
      (f.points u v k).B ≤ 2 * (‖x-u‖ + ‖y-v‖) := by
  change ‖f.coord x.1 y.1 - f.coord u.1 v.1‖ +
    ‖f.coord x.2 y.2 - f.coord u.2 v.2‖ ≤ _
  have hp : |x.1 - u.1| ≤ ‖x-u‖ := pair_fst (x-u)
  have hq : |x.2 - u.2| ≤ ‖x-u‖ := pair_snd (x-u)
  have ha : |y.1 - v.1| ≤ ‖y-v‖ := pair_fst (y-v)
  have hb : |y.2 - v.2| ≤ ‖y-v‖ := pair_snd (y-v)
  linarith [f.coord_bound x.1 y.1 u.1 v.1, f.coord_bound x.2 y.2 u.2 v.2]

/-- Extension by zero is used only to define a total ODE field. -/
def field (G : Ports f → Pair) (x y : Pair) : Pair := by
  classical
  exact if h : box x y then G (f.points x y h) else 0

theorem field_in (G : Ports f → Pair) {x y : Pair} (h : box x y) :
    f.field G x y = G (f.points x y h) := by
  simp [field, h]

theorem field_control (G : Ports f → Pair) (hs : ∀ p, ‖G p‖ ≤ 1)
    (hl : ∀ p q, ‖G p - G q‖ ≤ 10 * p.A.error q.A p.B q.B) :
    Controlled (f.field G) := by
  constructor
  · intro x y
    by_cases h : box x y
    · rw [f.field_in G h]
      exact hs _
    · simp [field, h]
  · intro x y u v h k
    rw [f.field_in G h, f.field_in G k]
    exact (hl _ _).trans (by linarith [f.points_diff h k])

variable [CompleteSpace E] {ρ : ℝ} (hr : |ρ| ≤ (1:ℝ)/1024)

def finiteField (d : ℕ) := f.field (fun p => p.slopes hr d)

theorem finite_control (d : ℕ) : Controlled (f.finiteField hr d) :=
  f.field_control _ (fun p => p.slopes_bound hr d)
    (fun p q => p.slopes_lipschitz hr d q)

/-- Existence of the paired ODE with the actual first and last directions
of the solved normal chain. Its time interval contains [-1/4,5/4]. -/
theorem paired_ode (d : ℕ) (v : Window) :
    ∃ α : ℝ → Pair, v.Solution (f.finiteField hr d) α :=
  v.exists_solution (f.finite_control hr d)

end Frame

end Billiards.Optics
