module

public import Billiards.OpticsEuler
public import Billiards.OpticsRationalField
public import Billiards.EntropyFieldNames

/-!
# Uniform computation of the two graphs in the optical ODE

At precision n we use a mesh of 2^(n+16) subintervals. A single program
evaluates the whole numerical update, rounding the new position back to
a pair of dyadics at each step. This avoids an assumption that a program
for a separate Picard iterate is already available uniformly in the
iteration index. All window data, target parameters and fields may vary
with the discrete input.

The field input in this theorem is a uniform algorithm on a dyadic box.
The application to a specific slope field requires that algorithm.
-/

@[expose] public section
noncomputable section
namespace Billiards.Effective

variable {X Y : Type} [Primcodable X] [Primcodable Y] {a b : X → Optics.Pair}

theorem PairNames.pull (ha : PairNames a) {i : Y → X} (hi : Computable i) :
    PairNames (fun y ↦ a (i y)) := ⟨ha.1.reindex hi,ha.2.reindex hi⟩

theorem PairNames.plus (ha : PairNames a) (hb : PairNames b) :
    PairNames (fun x ↦ a x + b x) := ⟨ha.1.add hb.1,ha.2.add hb.2⟩

theorem PairNames.times (ha : PairNames a) (hb : PairNames b) :
    PairNames (fun x ↦ a x * b x) := ⟨ha.1.multiply hb.1,ha.2.multiply hb.2⟩

theorem PairNames.scale {t : X → ℝ} (ht : Names t) (ha : PairNames a) :
    PairNames (fun x ↦ t x • a x) := ⟨ht.multiply ha.1,ht.multiply ha.2⟩

theorem PairNames.from_grid {d : X → GridPair} (hd : Computable d) :
    PairNames (fun x ↦ unpack (d x)) :=
  ⟨Names.dyadic (Computable.fst.comp hd),Names.dyadic (Computable.snd.comp hd)⟩

theorem nat_names {k : X → ℕ} (h : Computable k) : Names (fun x ↦ (k x : ℝ)) := by
  have hs : Names (fun x ↦ real (k x,0,0)) :=
    Names.dyadic (h.pair (Computable.const ((0,0) : ℕ × ℕ)))
  simpa [real] using hs

theorem step_names {k : X → ℕ} (h : Computable k) : Names (fun x ↦ step (k x)) := by
  have hs : Names (fun x ↦ real (1,0,k x)) :=
    Names.dyadic ((Computable.const 1).pair ((Computable.const 0).pair h))
  simpa [real,step] using hs

end Billiards.Effective

namespace Billiards.Optics.Window
open Billiards.Effective Metric Set
variable {X : Type} [Primcodable X]

structure Numerical (v : X → Window) : Prop where
  offsets : PairNames (fun x ↦ (v x).a)
  widths : PairNames (fun x ↦ (v x).b)
  initial : PairNames (fun x ↦ (v x).x₀)

variable {v : X → Window} {F : X → Pair → Pair → Pair} {t : X → ℝ}
    {α : X → ℝ → Pair}

abbrev Request (I : Type) := (I × ℕ) × ℕ × GridPair

def resolution (z : X × ℕ) : ℕ := 16+z.2
def increment (t : X → ℝ) (z : X × ℕ) : ℝ := t z.1 * step (resolution z)
def timeAt (t : X → ℝ) (z : Request X) : ℝ := z.2.1 * increment t z.1

theorem resolution_comp : Computable (resolution (X := X)) :=
  Primrec.nat_add.to_comp.comp (Computable.const 16) Computable.snd

theorem increment_names (ht : Names t) : Names (increment t) :=
  (ht.reindex Computable.fst).multiply (step_names resolution_comp)

theorem timeAt_names (ht : Names t) : Names (timeAt t) :=
  (nat_names (Computable.fst.comp Computable.snd)).multiply
    ((increment_names ht).reindex Computable.fst)

theorem ordinate_names (hv : Numerical v) (ht : Names t) :
    PairNames (fun z : Request X ↦ (v z.1.1).height (timeAt t z)) := by
  have hi : Computable (fun z : Request X ↦ z.1.1) := Computable.fst.comp Computable.fst
  exact (hv.offsets.pull hi).plus (PairNames.scale (timeAt_names ht) (hv.widths.pull hi))

def update (v : X → Window) (F : X → Pair → Pair → Pair)
    (t : X → ℝ) (z : Request X) : Pair :=
  unpack z.2.2 + increment t z.1 •
    (v z.1.1).rhs (F z.1.1) (timeAt t z) (unpack z.2.2)

/-- Outside the box the program may return an arbitrary value. The
error proof shows that such a call never occurs during integration. -/
theorem update_program (hv : Numerical v) (ht : Names t)
    (hc : ∀ x, Controlled (F x)) (hf : GridField F) :
    ∃ P : Request X → GridPair, Computable P ∧
    ∀ z : Request X, box (unpack z.2.2) ((v z.1.1).height (timeAt t z)) →
      ‖unpack (P z) - update v F t z‖ ≤ step (2*resolution z.1) := by
  have hi : Computable (fun z : Request X ↦ z.1.1) := Computable.fst.comp Computable.fst
  have hx : PairNames (fun z : Request X ↦ unpack z.2.2) :=
    PairNames.from_grid (Computable.snd.comp Computable.snd)
  obtain ⟨w,hw,he⟩ := hf.lift hc hi hx (ordinate_names hv ht)
  have hu := hx.plus (PairNames.scale ((increment_names ht).reindex Computable.fst)
    ((hv.widths.pull hi).times hw))
  obtain ⟨P,hp,h⟩ := hu.program
  have hm : Computable (fun z : Request X ↦ 2*resolution z.1) :=
    Primrec.nat_mul.to_comp.comp (Computable.const 2) (resolution_comp.comp Computable.fst)
  refine ⟨fun z ↦ P (z,2*resolution z.1),hp.comp (Computable.id.pair hm),?_⟩
  intro z hz
  have hh := h z (2*resolution z.1)
  rw [he z hz] at hh
  exact hh

theorem node_inside {t : ℝ} (ht : t ∈ Ioo (-2:ℝ) 2) {m i : ℕ} (hi : i < 2^m) :
    (i:ℝ) * (t * step m) ∈ Icc (-2:ℝ) 2 := by
  have hb : (i:ℝ) ≤ (2:ℝ)^m := by exact_mod_cast hi.le
  have hh := mul_le_mul_of_nonneg_right hb (step_pos m).le
  have hu : (2:ℝ)^m * step m = 1 := mul_inv_cancel₀ (by positivity)
  rw [hu] at hh
  apply abs_le.mp
  rw [mul_left_comm,abs_mul,abs_of_nonneg
    (mul_nonneg (Nat.cast_nonneg i) (step_pos m).le)]
  exact (mul_le_of_le_one_right (abs_nonneg _) hh).trans
    (abs_le.mpr (Ioo_subset_Icc_self ht))

theorem mesh_budget (n : ℕ) : 16 * step (16+n) ≤ step n :=
  (mul_le_mul_of_nonneg_right (by norm_num : (16:ℝ) ≤ 2^16)
    (step_pos _).le).trans_eq (lipschitz_budget 16 n)

set_option maxHeartbeats 500000 in
/-- Uniform evaluation, with the requested precision and the parameters
of the optical window both treated as inputs. -/
theorem solution_names (hv : Numerical v) (ht : Names t)
    (hb : ∀ x, t x ∈ Ioo (-2:ℝ) 2) (hc : ∀ x, Controlled (F x)) (hf : GridField F)
    (h : ∀ x, (v x).Solution (F x) (α x)) :
    PairNames (fun x ↦ α x (t x)) := by
  obtain ⟨P,hp,he⟩ := update_program hv ht hc hf
  obtain ⟨Q,hq,hd⟩ := hv.initial.program
  let start (z : X × ℕ) := Q (z.1,2*resolution z)
  have hs : Computable start := hq.comp (Computable.fst.pair
    (Primrec.nat_mul.to_comp.comp (Computable.const 2) resolution_comp))
  have hn : Computable (fun z : X × ℕ ↦ 2^resolution z : X × ℕ → ℕ) :=
    Coding.Effective.twoPow resolution_comp
  refine PairNames.of_program _ (iteratePairs_comp hs hp hn) ?_
  intro x n
  let z := (x,n)
  let u (i : ℕ) := unpack (iteratePairs start P z i)
  have h₀ : ‖u 0 - (v x).x₀‖ ≤ step (2*resolution z) := hd x _
  have hm : 16 ≤ resolution z := Nat.le_add_right _ _
  refine le_trans (euler_error (hc x) (h x) (hb x) hm u h₀ ?_) (mesh_budget n)
  intro i hi hu
  exact he (z,i,iteratePairs start P z i) ((v x).in_box (node_inside (hb x) hi) hu)

end Billiards.Optics.Window

namespace Billiards.Optics.Rational
open Billiards.Effective Set

/-- The input of a rational optical sweep is fully discrete. -/
def asRat (d : Number) : ℚ := ((d.1:ℚ)-d.2.1) * ((2:ℚ)^d.2.2)⁻¹
def asVec (q : GridPair) : Vec := (asRat q.1,asRat q.2)

theorem pair_asVec (q : GridPair) : pair (asVec q) = unpack q := by
  ext <;> simp [pair,asVec,asRat,unpack,real]

variable {X : Type} [Primcodable X]

/-- A single numerical program for evaluating a rational recurrence
on a grid. This is an explicit additional computability hypothesis. -/
def SweepNames (S : X → ℕ → Vec → Vec → Vec) : Prop :=
  PairNames (fun z : (X × GridPair × GridPair) × ℕ ↦
    pair (S z.1.1 z.2 (asVec z.1.2.1) (asVec z.1.2.2)))

theorem SweepNames.grid {S : X → ℕ → Vec → Vec → Vec}
    {F : X → Pair → Pair → Pair} (h : SweepNames S)
    (hS : ∀ x a b, box (pair a) (pair b) → ∀ n,
      ‖F x (pair a) (pair b) - pair (S x n a b)‖ ≤ precision n) :
    GridField F := by
  obtain ⟨P,hp,he⟩ := PairNames.program h
  have hn : Computable (fun z : (X × GridPair × GridPair) × ℕ ↦ z.2+1) :=
    Computable.succ.comp Computable.snd
  refine ⟨fun z ↦ P ((z.1,z.2+1),z.2+1),hp.comp ((Computable.fst.pair hn).pair hn),?_⟩
  intro x a b n hb
  have hb' : box (pair (asVec a)) (pair (asVec b)) := by rwa [pair_asVec,pair_asVec]
  have hh := hS x _ _ hb' (n+1)
  rw [pair_asVec,pair_asVec,norm_sub_rev,precision,one_div] at hh
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (he ((x,a,b),n+1) (n+1)) hh).trans_eq (half_step n))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : Frame E) {r : ℚ} (hr : |(r:ℝ)| ≤ (1:ℝ)/1024)
    {v : X → Window} {t : X → ℝ} {α : X → ℝ → Pair}

theorem paired_solution {d : X → ℕ} (hs : SweepNames (fun x ↦ finite (d x) r))
    (hv : Window.Numerical v) (ht : Names t) (hb : ∀ x, t x ∈ Ioo (-2:ℝ) 2)
    (h : ∀ x, (v x).Solution (f.finiteField hr (d x)) (α x)) :
    PairNames (fun x ↦ α x (t x)) :=
  Window.solution_names hv ht hb (fun x ↦ f.finite_control hr (d x))
    (hs.grid (fun x _ _ hxy n ↦ finite_error f hxy hr (d x) n)) h

theorem reference_solution (hs : SweepNames (fun _ : X ↦ limit r))
    (hv : Window.Numerical v) (ht : Names t) (hb : ∀ x, t x ∈ Ioo (-2:ℝ) 2)
    (h : ∀ x, (v x).Solution (f.refField hr) (α x)) :
    PairNames (fun x ↦ α x (t x)) :=
  Window.solution_names hv ht hb (fun _ ↦ f.ref_control hr)
    (hs.grid (fun _ _ _ hxy n ↦ limit_error f hxy hr n)) h

end Billiards.Optics.Rational
