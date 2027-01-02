module

public import Billiards.EntropyCylinder

/-! # Continuous finite evaluation across collisions

A finite walk branches at the first flight time. Both formulas agree at
the branch point. A uniform lower bound on flight times makes a fixed
number of recursive calls sufficient on any bounded time interval.
-/

@[expose] public section

noncomputable section
namespace Billiards.Entropy.FlightBase

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {F : X → X} {K : Set X} (R : FlightBase F K) {x : X} {t : ℝ}

def walk : ℕ → X → ℝ → Ambient X
  | 0, x, t => R.wrap x t
  | n+1, x, t =>
    if t ≤ R.roof x then R.wrap x t else walk n (F x) (t - R.roof x)

theorem walk_begin (n : ℕ) (h : t ≤ R.roof x) : R.walk n x t = R.wrap x t := by
  cases n with
  | zero => rfl
  | succ n => rw [walk, ite_eq_left h]

theorem walk_next (n : ℕ) (hx : x ∈ K) (h : R.roof x ≤ t) :
    R.walk (n+1) x t = R.walk n (F x) (t - R.roof x) := by
  rw [walk]
  split
  · have eq : t = R.roof x := by linarith
    rw [eq, sub_self, R.glue hx, R.walk_begin n (R.positive (R.invariant hx)).le]
  · rfl

theorem walk_stable (hx : x ∈ K) (n m : ℕ) (hn : 2*t ≤ n) (hle : n ≤ m) :
    R.walk n x t = R.walk m x t := by
  induction n generalizing x t m with
  | zero =>
    exact (R.walk_begin m (by push_cast at hn; linarith [R.lo x hx])).symm
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [walk, walk]
      split
      · rfl
      · exact ih (R.invariant hx) m (by push_cast at hn; linarith [R.lo x hx]) (by omega)

def forward (x : X) (t : ℝ) := R.walk ⌈2*t⌉₊ x t

theorem forward_at (hx : x ∈ K) (n : ℕ) (ht : 2*t ≤ n) :
    R.forward x t = R.walk n x t :=
  R.walk_stable hx _ n (Nat.le_ceil _) (Nat.ceil_le.mpr ht)

theorem forward_begin (h : t ≤ R.roof x) : R.forward x t = R.wrap x t :=
  R.walk_begin _ h

theorem forward_next (hx : x ∈ K) (t : ℝ) (ht : 0 ≤ t) :
    R.forward x (R.roof x + t) = R.forward (F x) t := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * (R.roof x + t))
  rw [R.forward_at hx (n+1) (by push_cast; linarith),
    R.walk_next n hx (by linarith), add_sub_cancel_left,
    R.forward_at (R.invariant hx) n (by linarith [R.lo x hx])]

variable {Z : Type*} [TopologicalSpace Z] {A : Set Z}

omit [NormedSpace ℝ X] in
theorem continuousOn_if {u v : Z → ℝ} {f g : Z → Ambient X}
    (hu : ContinuousOn u A) (hv : ContinuousOn v A)
    (hf : ContinuousOn f A) (hg : ContinuousOn g A)
    (he : ∀ z ∈ A, u z = v z → f z = g z) :
    ContinuousOn (fun z => if u z ≤ v z then f z else g z) A := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact hf.domRestrict.if_le hg.domRestrict hu.domRestrict hv.domRestrict
    (fun z hz => he z.val z.property hz)

theorem cont_walk {p : Z → X} {v : Z → ℝ} (hp : ContinuousOn p A)
    (hm : Set.MapsTo p A K) (hv : ContinuousOn v A) (n : ℕ) :
    ContinuousOn (fun z => R.walk n (p z) (v z)) A := by
  induction n generalizing p v with
  | zero => exact R.cont_wrap hp hm hv
  | succ n ih =>
    have hr := R.roof_cont.comp hp hm
    have hf := R.continuous.comp hp hm
    have hn := ih hf (R.invariant.comp hm) (hv.sub hr)
    simp only [walk]
    apply continuousOn_if hv hr (R.cont_wrap hp hm hv) hn
    intro z hz he
    simp only [Function.comp_apply, Pi.sub_apply] at he ⊢
    rw [he, sub_self, R.glue (hm hz), R.walk_begin n (R.positive (R.invariant (hm hz))).le]

theorem cont_forward {p : Z → X} {v : Z → ℝ} (hp : ContinuousOn p A)
    (hm : Set.MapsTo p A K) (hv : ContinuousOn v A) {M : ℝ} (hM : ∀ z ∈ A, v z ≤ M) :
    ContinuousOn (fun z => R.forward (p z) (v z)) A := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2*M)
  exact (R.cont_walk hp hm hv n).congr
    (fun z hz => R.forward_at (hm hz) n (by linarith [hM z hz]))

end Billiards.Entropy.FlightBase
