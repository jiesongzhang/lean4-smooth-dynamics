module

public import Billiards.Effective

/-! # Signed dyadic arithmetic and finite arrays of samples -/

@[expose] public section
namespace Billiards.Effective

/-- The positive and negative parts have a common binary exponent. -/
abbrev Number := ℕ × ℕ × ℕ

noncomputable def real (d : Number) : ℝ :=
  ((d.1:ℝ) - d.2.1) * ((2:ℝ)^d.2.2)⁻¹

def add (u v : Number) : Number :=
  (u.1*2^v.2.2 + v.1*2^u.2.2, u.2.1*2^v.2.2 + v.2.1*2^u.2.2, u.2.2+v.2.2)

def neg (u : Number) : Number := (u.2.1,u.1,u.2.2)

def scale (m : ℕ) (u : Number) : Number := (2^m*u.1,2^m*u.2.1,u.2.2)

def point (x : Number) (m i : ℕ) : Number := add x (i,0,m)

def quotient (m : ℕ) (x y : Number) : Number := scale m (add y (neg x))

noncomputable def step (m : ℕ) : ℝ := ((2:ℝ)^m)⁻¹

theorem step_pos (m : ℕ) : 0 < step m := by unfold step; positivity

theorem real_add (x y : Number) : real (add x y) = real x + real y := by
  simp only [real,add]
  push_cast
  rw [pow_add]
  field_simp
  ring

theorem real_neg (x : Number) : real (neg x) = -real x := by
  unfold real neg
  dsimp only
  ring

theorem real_scale (m : ℕ) (x : Number) : real (scale m x) = 2^m * real x := by
  simp only [real,scale]
  push_cast
  ring

theorem real_point (x : Number) (m i : ℕ) :
    real (point x m i) = real x + i*step m := by
  rw [point,real_add]
  simp [real,step]

theorem real_quotient (m : ℕ) (x y : Number) :
    real (quotient m x y) = (real y - real x) / step m := by
  rw [quotient,real_scale,real_add,real_neg,step,div_inv_eq_mul,sub_eq_add_neg,mul_comm]

variable {X : Type} [Primcodable X] {x y : X → Number} {m i : X → ℕ}

theorem add_comp (hx : Computable x) (hy : Computable y) :
    Computable (fun z ↦ add (x z) (y z)) := by
  have a := Primrec.nat_add.to_comp
  have b := Primrec.nat_mul.to_comp
  have p := Computable.snd.comp (Computable.snd.comp hx)
  have q := Computable.snd.comp (Computable.snd.comp hy)
  have r := Coding.Effective.twoPow p
  have s := Coding.Effective.twoPow q
  exact (a.comp (b.comp (Computable.fst.comp hx) s) (b.comp (Computable.fst.comp hy) r)).pair
    ((a.comp (b.comp (Computable.fst.comp (Computable.snd.comp hx)) s)
      (b.comp (Computable.fst.comp (Computable.snd.comp hy)) r)).pair (a.comp p q))

theorem point_comp (hx : Computable x) (hm : Computable m) (hi : Computable i) :
    Computable (fun z ↦ point (x z) (m z) (i z)) :=
  add_comp hx (hi.pair ((Computable.const 0).pair hm))

theorem quotient_comp (hm : Computable m) (hx : Computable x) (hy : Computable y) :
    Computable (fun z ↦ quotient (m z) (x z) (y z)) := by
  have hn : Computable (fun z ↦ neg (x z)) :=
    (Computable.fst.comp (Computable.snd.comp hx)).pair
      ((Computable.fst.comp hx).pair (Computable.snd.comp (Computable.snd.comp hx)))
  have hs := add_comp hy hn
  have hp := Coding.Effective.twoPow hm
  have b := Primrec.nat_mul.to_comp
  exact (b.comp hp (Computable.fst.comp hs)).pair
    ((b.comp hp (Computable.fst.comp (Computable.snd.comp hs))).pair
      (Computable.snd.comp (Computable.snd.comp hs)))

def tabulate (g : ℕ → Number) (n : ℕ) : List Number := (List.range n).map g

theorem entry {n i : ℕ} (g : ℕ → Number) (h : i < n) : (tabulate g n).getI i = g i := by
  simp [tabulate,List.getI_eq_getElem?_getD,List.getElem?_eq_getElem,h]

theorem tabulate_comp {g : X → ℕ → Number} (hg : Computable₂ g) (hm : Computable m) :
    Computable (fun z ↦ tabulate (g z) (m z)) := by
  have h : Computable₂ (fun z : X ↦ fun s : ℕ × List Number ↦ s.2 ++ [g z s.1]) :=
    (Computable.list_concat.comp (Computable.snd.comp Computable.snd)
      (hg.comp Computable.fst (Computable.fst.comp Computable.snd))).to₂
  apply (Computable.nat_rec hm (Computable.const []) h).of_eq
  intro z
  induction m z with
  | zero => rfl
  | succ n ih =>
    simp only [ih,tabulate,List.range_succ,List.map_append,List.map_singleton]
    rfl

end Billiards.Effective
