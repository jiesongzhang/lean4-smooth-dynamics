module

public import Billiards.RestartMesh
public import Billiards.OpticsPicard

/-!
# Evaluation of a controlled field at a pair of named arguments

The grid procedure is required to be accurate only on the closed optical
box. We clip each dyadic input to the box by signed dyadic arithmetic.
This projection is nonexpanding, so the procedure also works at points
on the boundary without deciding whether a named real belongs to the box.
-/

@[expose] public section

noncomputable section
namespace Billiards.Optics

open Billiards.Effective

/-- One program for a family of slope fields, evaluated on the dyadic grid. -/
def GridField {X : Type} [Primcodable X] (F : X → Pair → Pair → Pair) : Prop :=
  ∃ P : (X × GridPair × GridPair) × ℕ → GridPair, Computable P ∧
    ∀ x a b n, box (unpack a) (unpack b) →
      ‖unpack (P ((x,a,b),n)) - F x (unpack a) (unpack b)‖ ≤ step n

namespace GridField

/-! ## Exact dyadic clipping -/

def positivePart (q : Number) : Number := (q.1 - q.2.1, 0, q.2.2)

def raiseTo (l q : Number) : Number :=
  Effective.add l (positivePart (Effective.add q (Effective.neg l)))

def interval (l u q : Number) : Number :=
  Effective.neg (raiseTo (Effective.neg u) (Effective.neg (raiseTo l q)))

def clip (c q : Number) : Number :=
  interval (Effective.add c (0,1,7)) (Effective.add c (1,0,7)) q

def grid (c q : GridPair) : GridPair := (clip c.1 q.1, clip c.2 q.2)

def centerCode : GridPair := ((0,1,0),(1,0,0))

def zeroCode : GridPair := ((0,0,0),(0,0,0))

theorem real_positivePart (q : Number) : real (positivePart q) = max 0 (real q) := by
  simp only [real, positivePart, Nat.cast_zero, sub_zero]
  rcases le_total q.2.1 q.1 with h | h
  · have hh : (q.2.1 : ℝ) ≤ q.1 := by exact_mod_cast h
    rw [Nat.cast_sub h]
    exact (max_eq_right (mul_nonneg (sub_nonneg.mpr hh)
      (by positivity : (0:ℝ) ≤ ((2:ℝ)^q.2.2)⁻¹))).symm
  · have hh : (q.1 : ℝ) ≤ q.2.1 := by exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, zero_mul]
    exact (max_eq_left (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hh) (by positivity : (0:ℝ) ≤ ((2:ℝ)^q.2.2)⁻¹))).symm

theorem real_raiseTo (l q : Number) : real (raiseTo l q) = max (real l) (real q) := by
  rw [raiseTo, real_add, real_positivePart, real_add, real_neg]
  rcases le_total (real l) (real q) with h | h
  · rw [max_eq_right (by linarith : 0 ≤ real q + -real l), max_eq_right h]
    ring
  · rw [max_eq_left (by linarith : real q + -real l ≤ 0), add_zero, max_eq_left h]

theorem real_interval (l u q : Number) :
    real (interval l u q) = min (real u) (max (real l) (real q)) := by
  rw [interval, real_neg, real_raiseTo, real_neg, real_neg, real_raiseTo]
  rcases le_total (real u) (max (real l) (real q)) with h | h
  · rw [max_eq_left (neg_le_neg h), neg_neg, min_eq_left h]
  · rw [max_eq_right (neg_le_neg h), neg_neg, min_eq_right h]

section Computation

variable {Z : Type} [Primcodable Z] {q : Z → Number}

theorem neg_program (h : Computable q) : Computable (fun z => Effective.neg (q z)) :=
  (Computable.fst.comp (Computable.snd.comp h)).pair
    ((Computable.fst.comp h).pair (Computable.snd.comp (Computable.snd.comp h)))

theorem positive_program (h : Computable q) : Computable (fun z => positivePart (q z)) :=
  (Primrec.nat_sub.to_comp.comp (Computable.fst.comp h)
    (Computable.fst.comp (Computable.snd.comp h))).pair
    ((Computable.const 0).pair (Computable.snd.comp (Computable.snd.comp h)))

theorem raise_program (l : Number) (h : Computable q) : Computable (fun z => raiseTo l (q z)) :=
  add_comp (Computable.const l)
    (positive_program (add_comp h (Computable.const (Effective.neg l))))

theorem interval_program (l u : Number) (h : Computable q) :
    Computable (fun z => interval l u (q z)) :=
  neg_program (raise_program (Effective.neg u) (neg_program (raise_program l h)))

theorem clip_program (c : Number) (h : Computable q) :
    Computable (fun z => clip c (q z)) :=
  interval_program (Effective.add c (0,1,7)) (Effective.add c (1,0,7)) h

theorem grid_program (c : GridPair) {p : Z → GridPair} (h : Computable p) :
    Computable (fun z => grid c (p z)) :=
  (clip_program c.1 (Computable.fst.comp h)).pair
    (clip_program c.2 (Computable.snd.comp h))

end Computation

/-! ## The projection in the supremum norm -/

def restrictCoord (c x : ℝ) := min (c + 1/128) (max (c - 1/128) x)

def project (c x : Pair) : Pair := (restrictCoord c.1 x.1, restrictCoord c.2 x.2)

theorem real_clip (c q : Number) : real (clip c q) = restrictCoord (real c) (real q) := by
  have lo : real (0,1,7) = -((1:ℝ)/128) := by norm_num [real]
  have hi : real (1,0,7) = (1:ℝ)/128 := by norm_num [real]
  rw [clip, real_interval, real_add, real_add, hi, lo, restrictCoord, sub_eq_add_neg]

theorem unpack_grid (c q : GridPair) : unpack (grid c q) = project (unpack c) (unpack q) :=
  Prod.ext (real_clip c.1 q.1) (real_clip c.2 q.2)

theorem unpack_center (q : GridPair) : unpack (grid centerCode q) = project centers (unpack q) := by
  rw [unpack_grid, show unpack centerCode = centers by norm_num [centerCode, unpack, real, centers]]

theorem unpack_zero (q : GridPair) : unpack (grid zeroCode q) = project 0 (unpack q) := by
  have e : unpack zeroCode = (0 : Pair) := by
    apply Prod.ext <;> norm_num [zeroCode, unpack, real]
  rw [unpack_grid, e]

theorem restrictCoord_mem (c x : ℝ) : |restrictCoord c x - c| ≤ 1/128 := by
  have lower : c - 1/128 ≤ restrictCoord c x :=
    le_min (by linarith : c - 1/128 ≤ c + 1/128) (le_max_left _ x)
  have upper : restrictCoord c x ≤ c + 1/128 := min_le_left _ _
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem restrictCoord_fixed {c x : ℝ} (h : |x-c| ≤ 1/128) : restrictCoord c x = x := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  rw [restrictCoord, max_eq_right (by linarith : c - 1/128 ≤ x), min_eq_right (by linarith : x ≤ c + 1/128)]

theorem restrictCoord_upper (c : ℝ) {x y r : ℝ} (hr : 0 ≤ r) (h : x-y ≤ r) :
    restrictCoord c x - restrictCoord c y ≤ r := by
  rw [sub_le_iff_le_add]
  unfold restrictCoord
  rcases le_total (c + 1/128) (max (c - 1/128) y) with h' | h'
  · rw [min_eq_left h']
    exact (min_le_left _ _).trans (le_add_of_nonneg_left hr)
  · rw [min_eq_right h']
    refine (min_le_right _ _).trans (max_le ?_ ?_)
    · exact (le_max_left _ _).trans (le_add_of_nonneg_left hr)
    · linarith [le_max_right (c - 1/128) y]

theorem restrictCoord_near (c : ℝ) {x y r : ℝ} (h : |x-y| ≤ r) :
    |restrictCoord c x - restrictCoord c y| ≤ r := by
  have hr := (abs_nonneg _).trans h
  have a := restrictCoord_upper c hr ((le_abs_self (x-y)).trans h)
  have h' : |y-x| ≤ r := by rwa [abs_sub_comm]
  have b := restrictCoord_upper c hr ((le_abs_self (y-x)).trans h')
  exact abs_le.mpr ⟨by linarith, a⟩

theorem project_mem (c x : Pair) : ‖project c x - c‖ ≤ (1:ℝ)/128 := by
  simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
  exact max_le (restrictCoord_mem c.1 x.1) (restrictCoord_mem c.2 x.2)

theorem project_fixed {c x : Pair} (h : ‖x - c‖ ≤ (1:ℝ)/128) : project c x = x := by
  simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, max_le_iff] at h
  exact Prod.ext (restrictCoord_fixed h.1) (restrictCoord_fixed h.2)

theorem project_near (c : Pair) {x y : Pair} {r : ℝ} (h : ‖x-y‖ ≤ r) :
    ‖project c x - project c y‖ ≤ r := by
  simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, max_le_iff] at h ⊢
  exact ⟨restrictCoord_near c.1 h.1, restrictCoord_near c.2 h.2⟩

theorem project_box (x y : Pair) : box (project centers x) (project 0 y) :=
  ⟨project_mem _ _, by simpa only [sub_zero] using project_mem 0 y⟩

theorem grid_box (a b : GridPair) : box (unpack (grid centerCode a)) (unpack (grid zeroCode b)) := by
  rw [unpack_center, unpack_zero]
  exact project_box _ _

/-! ## Six guard bits cover grid error and both argument errors -/

theorem estimate {G : Pair → Pair → Pair} (hc : Controlled G) (a b : Pair)
    (p q : GridPair) (z : Pair) (n : ℕ)
    (ha : ‖unpack p - a‖ ≤ step (6+n)) (hb : ‖unpack q - b‖ ≤ step (6+n))
    (hz : ‖z - G (unpack (grid centerCode p)) (unpack (grid zeroCode q))‖ ≤ step (6+n)) :
    ‖z - G (project centers a) (project 0 b)‖ ≤ step n := by
  rw [unpack_center, unpack_zero] at hz
  have hl := hc.lip _ _ _ _ (project_box (unpack p) (unpack q)) (project_box a b)
  have hd := (norm_sub_le_norm_sub_add_norm_sub z
    (G (project centers (unpack p)) (project 0 (unpack q)))
    (G (project centers a) (project 0 b))).trans (add_le_add hz hl)
  have he : (64:ℝ) * step (6+n) = step n := by
    simpa only [show (2:ℝ)^6 = 64 by norm_num] using lipschitz_budget 6 n
  linarith [project_near centers ha, project_near 0 hb, step_pos (6+n)]

variable {X : Type} [Primcodable X] {F : X → Pair → Pair → Pair}

/-- Lift a dyadic field program to named real arguments. The value off
the box is defined by first projecting to the box. -/
theorem lift (h : GridField F) (hc : ∀ x, Controlled (F x))
    {Y : Type} [Primcodable Y] {j : Y → X} (hj : Computable j)
    {a b : Y → Pair} (ha : PairNames a) (hb : PairNames b) :
    ∃ w : Y → Pair, PairNames w ∧ ∀ y, box (a y) (b y) → w y = F (j y) (a y) (b y) := by
  obtain ⟨P,hp,ep⟩ := h
  obtain ⟨A,hA,eA⟩ := ha.program
  obtain ⟨B,hB,eB⟩ := hb.program
  let w (y : Y) := F (j y) (project centers (a y)) (project 0 (b y))
  let m (z : Y × ℕ) := 6 + z.2
  let i (z : Y × ℕ) := (z.1, m z)
  let d (z : Y × ℕ) := ((j z.1, grid centerCode (A (i z)), grid zeroCode (B (i z))), m z)
  have hm : Computable m := Primrec.nat_add.to_comp.comp (Computable.const 6) Computable.snd
  have hi : Computable i := Computable.fst.pair hm
  have hd : Computable d :=
    ((hj.comp Computable.fst).pair ((grid_program centerCode (hA.comp hi)).pair
      (grid_program zeroCode (hB.comp hi)))).pair hm
  refine ⟨w, PairNames.of_program (fun z => P (d z)) (hp.comp hd) ?_, ?_⟩
  · intro y n
    exact estimate (hc (j y)) (a y) (b y) (A (y,6+n)) (B (y,6+n))
      (unpack (P (d (y,n)))) n (eA y (6+n)) (eB y (6+n))
      (ep (j y) _ _ (6+n) (grid_box (A (y,6+n)) (B (y,6+n))))
  · intro y hy
    have h₀ : ‖b y - 0‖ ≤ (1:ℝ)/128 := by rw [sub_zero]; exact hy.2
    unfold w
    rw [project_fixed hy.1, project_fixed h₀]

end GridField
end Billiards.Optics
