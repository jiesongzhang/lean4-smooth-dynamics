module

public import Billiards.EntropyOval

/-!
# Continuous-time billiard motion by finite flight histories

The value at an impact uses the outgoing velocity. A trajectory to a
finite time is a sequence of strictly positive flights ending in an
optional free flight. The strict interior condition makes this a
deterministic relation. Its extension by zero outside this domain is
irrelevant on trajectories admitting arbitrarily long flight histories.
-/

@[expose] public section

noncomputable section
namespace Billiards.Flow

open Entropy Optics
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def advance (p : E × E) (s : ℝ) : E × E := (p.1 + s • p.2, p.2)

@[simp] theorem advance_zero (p : E × E) : advance p 0 = p := by simp [advance]

theorem advance_add (p : E × E) (s t : ℝ) :
    advance p (s+t) = advance (advance p s) t := by
  simp [advance, add_smul, add_assoc]

variable (O : Oval E)

/-- Motion along a segment with no collision, even at the endpoint. -/
structure Clear (p : E × E) (s : ℝ) : Prop where
  nonneg : 0 ≤ s
  inside : ∀ u : ℝ, 0 < u → u ≤ s → (advance p u).1 ∈ interior O.body

/-- A flight up to and including its next collision. -/
structure Impact (p : E × E) (s : ℝ) (q : E × E) : Prop where
  pos : 0 < s
  inside : ∀ u : ℝ, 0 < u → u < s → (advance p u).1 ∈ interior O.body
  endpoint : (advance p s).1 = q.1
  boundary : q.1 ∈ frontier O.body
  reflect : bounce p.2 (O.normal q.1) = q.2

/-- A finite initial portion of a genuine billiard trajectory. -/
inductive At : E × E → ℝ → E × E → Prop
  | free {p s} (a : Clear O p s) : At p s (advance p s)
  | hit {p q r s t} (a : Impact O p s q) (b : At q t r) : At p (s+t) r

variable {O} {p q r z : E × E} {s t u : ℝ}

theorem At.nonneg (h : At O p s q) : 0 ≤ s := by
  induction h with
  | free a => exact a.nonneg
  | hit a _ ih => exact add_nonneg a.pos.le ih

theorem Clear.before (a : Clear O p s) (b : Impact O p t q) : s < t := by
  by_contra! he
  have h := a.inside t b.pos he
  rw [b.endpoint] at h
  exact b.boundary.2 h

theorem Impact.clear (a : Impact O p s q) (hu : 0 ≤ u) (hs : u < s) :
    Clear O p u :=
  ⟨hu, fun v hv h => a.inside v hv (h.trans_lt hs)⟩

theorem Impact.unique (a : Impact O p s q) (b : Impact O p t r) : s = t ∧ q = r := by
  have e : s = t := by
    rcases lt_trichotomy s t with h | h | h
    · exact (lt_irrefl s ((b.clear a.pos.le h).before a)).elim
    · exact h
    · exact (lt_irrefl t ((a.clear b.pos.le h).before b)).elim
  subst t
  have ep := a.endpoint.symm.trans b.endpoint
  exact ⟨rfl, Prod.ext ep (by rw [← a.reflect, ← b.reflect, ep])⟩

theorem Impact.after (a : Impact O p s q) (ht : 0 ≤ t) (h : At O p (s+t) z) :
    At O q t z := by
  generalize e : s+t = v at h
  cases h with
  | free b => linarith [b.before a]
  | @hit _ r _ d u b c =>
    obtain ⟨ed, eq⟩ := a.unique b
    rw [eq, show t = u by linarith]
    exact c

theorem Clear.endpoint (a : Clear O p s) (h : At O p s z) : z = advance p s := by
  cases h with
  | free => rfl
  | hit b c => exfalso; linarith [a.before b, c.nonneg]

theorem At.unique (h : At O p t q) (k : At O p t r) : q = r := by
  induction h with
  | free a => exact (a.endpoint k).symm
  | hit a b ih => exact ih (a.after b.nonneg k)

theorem Clear.add (a : Clear O p s) (b : Clear O (advance p s) t) :
    Clear O p (s+t) := by
  refine ⟨add_nonneg a.nonneg b.nonneg, fun u hu hv => ?_⟩
  rcases le_or_gt u s with us | us
  · exact a.inside u hu us
  have h := b.inside (u-s) (by linarith) (by linarith)
  rwa [← advance_add, show s + (u-s) = u by ring] at h

theorem Clear.hit (a : Clear O p s) (b : Impact O (advance p s) t q) :
    Impact O p (s+t) q := by
  refine ⟨add_pos_of_nonneg_of_pos a.nonneg b.pos, ?_, ?_, b.boundary, b.reflect⟩
  · intro u hu hv
    rcases le_or_gt u s with us | us
    · exact a.inside u hu us
    have h := b.inside (u-s) (by linarith) (by linarith)
    rwa [← advance_add, show s + (u-s) = u by ring] at h
  · rw [advance_add]
    exact b.endpoint

theorem Clear.prepend (a : Clear O p s) (h : At O (advance p s) t z) :
    At O p (s+t) z := by
  cases h with
  | free b =>
    rw [← advance_add]
    exact .free (a.add b)
  | hit b c =>
    rw [← add_assoc]
    exact .hit (a.hit b) c

theorem Clear.after (a : Clear O p s) (ht : 0 ≤ t) (h : At O p (s+t) z) :
    At O (advance p s) t z := by
  generalize e : s+t = v at h
  cases h with
  | free b =>
    rw [← e, advance_add]
    refine .free ⟨ht, fun u hu hv => ?_⟩
    rw [← advance_add]
    exact b.inside _ (by linarith [a.nonneg]) (by linarith)
  | @hit _ r _ d u b c =>
    have hs := a.before b
    rw [show t = (d-s)+u by linarith]
    refine .hit ?_ c
    refine ⟨by linarith, ?_, ?_, b.boundary, b.reflect⟩
    · intro v hv hv'
      rw [← advance_add]
      exact b.inside _ (by linarith [a.nonneg]) (by linarith)
    · rw [← advance_add, show s + (d-s) = d by ring]
      exact b.endpoint

def select (p : E × E → Prop) : E × E :=
  if h : ∃ z, p z then h.choose else 0

def motion (O : Oval E) (t : ℝ) (p : E × E) : E × E := select (At O p t)

theorem At.value (h : At O p t q) : motion O t p = q := by
  unfold motion select
  split
  · rename_i he
    exact he.choose_spec.unique h
  · rename_i hn
    exact (hn ⟨q, h⟩).elim

theorem Clear.value (a : Clear O p s) : motion O s p = advance p s :=
  (At.free a).value

theorem motion_zero (O : Oval E) (p : E × E) : motion O 0 p = p := by
  have a : Clear O p 0 := ⟨le_rfl, fun _ hu hv => (hu.not_ge hv).elim⟩
  rw [a.value, advance_zero]

theorem Impact.shift (a : Impact O p s q) (ht : 0 ≤ t) :
    motion O (s+t) p = motion O t q :=
  congrArg select (funext fun _ => propext ⟨a.after ht, At.hit a⟩)

theorem Clear.shift (a : Clear O p s) (ht : 0 ≤ t) :
    motion O (s+t) p = motion O t (advance p s) :=
  congrArg select (funext fun _ => propext ⟨a.after ht, a.prepend⟩)

end Billiards.Flow
