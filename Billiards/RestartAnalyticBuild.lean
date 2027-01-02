module

public import Billiards.RestartAnalyticHits
public import Billiards.RestartAnalyticDefining
public import Billiards.RestartAnalyticBoundary

/-!
# The full parallel family is constructed from the oval

The parameter line need not be inside the table. The lines that cross the
interior form an open convex parameter interval. Starting at their outgoing
ends, the reflected velocities point strictly inwards, allowing the
construction to continue for every finite reflection count.
-/

@[expose] public section

noncomputable section
namespace Billiards.AnalyticObstruction

open Entropy Optics Filter
open scoped InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {O : Oval E} {p v : E}

theorem Regular.inward (h : Regular O) (hp : p ∈ frontier O.body)
    (hv : ⟪v, O.normal p⟫_ℝ < 0) :
    ∃ t : ℝ, 0 < t ∧ p + t • v ∈ interior O.body := by
  obtain ⟨G, _, _, _, hg, law⟩ := h p hp
  have he := law.self_of_nhds.1.mpr hp
  refine negative_direction he hg (law.mono fun _ k => k.2.2) ?_
  change ⟪O.normal p,v⟫_ℝ < 0
  rwa [real_inner_comm]

def secants (O : Oval E) (v a b : E) : Set ℝ :=
  {x | Secant O (a + x • b) v}

theorem secants_open (O : Oval E) (v a b : E) : IsOpen (secants O v a b) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨t, ht⟩
  have hc : ContinuousAt (fun u : ℝ => a + u • b + t • v) x := by fun_prop
  exact (hc.eventually (isOpen_interior.mem_nhds ht)).mono fun _ hu => ⟨t, hu⟩

theorem secants_convex (O : Oval E) (v a b : E) : Convex ℝ (secants O v a b) := by
  rintro x ⟨s, hs⟩ y ⟨t, ht⟩ α β hα hβ he
  refine ⟨α*s + β*t, ?_⟩
  rw [smul_eq_mul, smul_eq_mul]
  have e : a + (α*x + β*y) • b + (α*s + β*t) • v =
      α • (a + x • b + s • v) + β • (a + y • b + t • v) := by
    calc
      _ = (α+β) • a + (α*x + β*y) • b + (α*s + β*t) • v := by rw [he, one_smul]
      _ = _ := by module
  rw [e]
  exact O.strict.convex.interior hs ht hα hβ he

def next (O : Oval E) (z : E × E) : E × E :=
  let p := z.1 + displacement O z.1 z.2 • z.2
  (p, bounce z.2 (O.normal p))

def Valid (O : Oval E) (z : E × E) : Prop := Secant O z.1 z.2 ∧ ‖z.2‖ = 1

theorem Valid.selected_end {z : E × E} (hz : Valid O z) :
    (next O z).1 ∈ frontier O.body ∧ 0 < ⟪z.2, O.normal (next O z).1⟫_ℝ :=
  selected hz.1 hz.2

theorem Valid.advance {z : E × E} (hz : Valid O z) (h : Regular O) :
    Valid O (next O z) ∧ 0 < displacement O (next O z).1 (next O z).2 := by
  obtain ⟨hb, hi⟩ := hz.selected_end
  have hn := O.unit _ hb
  have hu : ‖(next O z).2‖ = 1 := (Flow.bounce_norm z.2 _ hn).trans hz.2
  have hv : ⟪(next O z).2, O.normal (next O z).1⟫_ℝ < 0 := by
    change ⟪bounce z.2 (O.normal (next O z).1), _⟫_ℝ < 0
    rw [bounce, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn]
    linarith
  obtain ⟨t, ht, he⟩ := h.inward hb hv
  have hs : Secant O (next O z).1 (next O z).2 := ⟨t, he⟩
  exact ⟨⟨hs, hu⟩, ht.trans ((selected hs hu).after he)⟩

def iterateRay (O : Oval E) (v a b : E) (n : ℕ) (x : ℝ) : E × E :=
  (next O)^[n] (a + x • b, v)

theorem iterate_succ (O : Oval E) (v a b : E) (n : ℕ) (x : ℝ) :
    iterateRay O v a b (n+1) x = next O (iterateRay O v a b n x) :=
  Function.iterate_succ_apply' _ _ _

theorem valid_iterate (reg : Regular O) (hv : ‖v‖ = 1) (a b : E) (n : ℕ) (x : ℝ)
    (hx : x ∈ secants O v a b) : Valid O (iterateRay O v a b n x) := by
  induction n with
  | zero => exact ⟨hx, hv⟩
  | succ n ih =>
    rw [iterate_succ]
    exact (ih.advance reg).1

def family (reg : Regular O) (hv : ‖v‖ = 1) (a b : E) : Rays O v where
  J := secants O v a b
  domain := secants_open _ _ _ _
  connected := (secants_convex _ _ _ _).isPreconnected
  p n x := (iterateRay O v a b n x).1
  u n x := (iterateRay O v a b n x).2
  d n x := displacement O (iterateRay O v a b n x).1 (iterateRay O v a b n x).2
  start := by
    intro x _
    change AnalyticAt ℝ (fun u : ℝ => a + u • b) x
    exact analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  initial := fun _ _ => rfl
  unit := hv
  step := by
    intro n x _
    rw [iterate_succ]
    rfl
  forward := by
    intro n x hx
    rw [iterate_succ]
    exact ((valid_iterate reg hv a b n x hx).advance reg).2
  wall := by
    intro n x hx
    rw [iterate_succ]
    exact (valid_iterate reg hv a b n x hx).selected_end.1
  incoming := by
    intro n x hx
    rw [iterate_succ]
    exact (valid_iterate reg hv a b n x hx).selected_end.2
  reflect := by
    intro n x _
    rw [iterate_succ]
    rfl

end Billiards.AnalyticObstruction
