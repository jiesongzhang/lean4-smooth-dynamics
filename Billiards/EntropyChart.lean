module

public import Billiards.EntropyWalk

/-!
# A chart extending through the two faces of the suspension

Start sufficiently many collisions in the past that the requested time
is nonnegative. Moving the start even farther into the past has no effect.
On each bounded strip the same integer suffices for all starting phases.
-/

@[expose] public section

noncomputable section
namespace Billiards.Entropy.FlightBase

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {F : X → X} {K : Set X} (R : FlightBase F K) {x : X} {t : ℝ}

def past : ℕ → X → ℝ
  | 0, _ => 0
  | n+1, x => past n x + R.roof (R.back.inverse^[n+1] x)

omit [NormedSpace ℝ X] in
theorem past_bounds (hx : x ∈ K) (n : ℕ) :
    (n : ℝ) / 2 ≤ R.past n x ∧ R.past n x ≤ 4 * n := by
  induction n with
  | zero => simp [past]
  | succ n ih =>
    have hk := R.back.maps.iterate (n+1) hx
    rw [past, Nat.cast_succ]
    constructor <;> linarith [R.lo _ hk, R.hi _ hk]

omit [NormedSpace ℝ X] in
theorem past_shift (hx : x ∈ K) (n : ℕ) :
    R.past (n+1) (F x) = R.roof x + R.past n x := by
  induction n with
  | zero => simp [past, R.back.left x hx]
  | succ n ih =>
    rw [past, ih, Function.iterate_succ_apply, R.back.left x hx, past, add_assoc]

omit [NormedSpace ℝ X] in
theorem past_cont (n : ℕ) : ContinuousOn (R.past n) K := by
  induction n with
  | zero => exact continuousOn_const
  | succ n ih =>
    exact ih.add (R.roof_cont.comp (R.back.continuous.iterate R.back.maps (n+1))
      (R.back.maps.iterate (n+1)))

def curve (n : ℕ) (x : X) (t : ℝ) : Ambient X :=
  R.forward (R.back.inverse^[n] x) (R.past n x + t)

theorem curve_step (hx : x ∈ K) (n : ℕ) (ht : 0 ≤ R.past n x + t) :
    R.curve (n+1) x t = R.curve n x t := by
  rw [curve, curve, past, add_comm (R.past n x), add_assoc,
    R.forward_next (R.back.maps.iterate (n+1) hx) _ ht,
    Function.iterate_succ_apply', R.back.right _ (R.back.maps.iterate n hx)]

theorem curve_eq (hx : x ∈ K) (n m : ℕ) (ht : -2*t ≤ n) (hn : n ≤ m) :
    R.curve m x t = R.curve n x t := by
  induction m, hn using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    have h : (n:ℝ) ≤ m := by exact_mod_cast hm
    rw [R.curve_step hx m (by linarith [(R.past_bounds hx m).1]), ih]

def chart (x : X) (t : ℝ) := R.curve ⌈-2*t⌉₊ x t

theorem chart_at (hx : x ∈ K) (n : ℕ) (ht : -2*t ≤ n) :
    R.chart x t = R.curve n x t :=
  (R.curve_eq hx ⌈-2*t⌉₊ n (Nat.le_ceil _) (Nat.ceil_le.mpr ht)).symm

theorem chart_wrap (hx : x ∈ K) (ht : t ∈ Set.Icc 0 (R.roof x)) :
    R.chart x t = R.wrap x t := by
  rw [R.chart_at hx 0 (by push_cast; linarith [ht.1]), curve, past, zero_add,
    Function.iterate_zero_apply, R.forward_begin ht.2]

theorem chart_glue (hx : x ∈ K) (t : ℝ) :
    R.chart x (R.roof x + t) = R.chart (F x) t := by
  obtain ⟨n, hn⟩ := exists_nat_gt (-2*t)
  rw [R.chart_at hx n (by linarith [R.lo _ hx]),
    R.chart_at (R.invariant hx) (n+1) (by push_cast; linarith), curve, curve,
    R.past_shift hx, Function.iterate_succ_apply, R.back.left x hx]
  congr 1
  ring

theorem chart_back (hx : x ∈ K) (t : ℝ) (n : ℕ) :
    R.chart x t = R.chart (R.back.inverse^[n] x) (R.past n x + t) := by
  induction n with
  | zero => simp [past]
  | succ n ih =>
    rw [past, add_comm (R.past n x), add_assoc, R.chart_glue (R.back.maps.iterate (n+1) hx),
      Function.iterate_succ_apply', R.back.right _ (R.back.maps.iterate n hx)]
    exact ih

theorem cont_chart {Z : Type*} [TopologicalSpace Z] {A : Set Z}
    {p : Z → X} {v : Z → ℝ} (hp : ContinuousOn p A)
    (hm : Set.MapsTo p A K) (hv : ContinuousOn v A)
    {a b : ℝ} (bounded : ∀ z ∈ A, v z ∈ Set.Icc a b) :
    ContinuousOn (fun z => R.chart (p z) (v z)) A := by
  obtain ⟨n, hn⟩ := exists_nat_gt (-2*a)
  have h₁ := (R.back.continuous.iterate R.back.maps n).comp hp hm
  have h₂ := (((R.past_cont n).comp hp hm).add hv)
  have high : ∀ z ∈ A, R.past n (p z) + v z ≤ 4 * n + b :=
    fun z hz => add_le_add (R.past_bounds (hm hz) n).2 (bounded z hz).2
  have h := R.cont_forward h₁ ((R.back.maps.iterate n).comp hm) h₂ high
  exact h.congr (fun z hz => R.chart_at (hm hz) n (by linarith [(bounded z hz).1]))

end Billiards.Entropy.FlightBase
