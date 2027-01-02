module

public import Mathlib

/-!
# The interval geometry of parallel beams

A beam is a closed interval of positive width with its affine parametrization.
We keep the margin used by the cutoff in Proposition 2.1, including at the
endpoints, and track it under restriction and affine composition.
-/

@[expose] public section
noncomputable section

namespace Billiards.Coding

@[ext] structure Beam where
  left : ℝ
  width : ℝ
  pos : 0 < width

namespace Beam

variable (I J K L : Beam)

def point (x : ℝ) : ℝ := I.left + I.width * x

def body : Set ℝ := Set.Icc I.left (I.left + I.width)

def lower : ℝ := I.left - I.width / 4
def upper : ℝ := I.left + 5 * I.width / 4
def enlarged : Set ℝ := Set.Icc I.lower I.upper

def Separated : Prop := I.upper < J.lower ∨ J.upper < I.lower

def unit : Beam := ⟨0,1,one_pos⟩

def Inside : Prop := 0 ≤ I.left ∧ I.left + I.width ≤ 1

def sub : Beam :=
  ⟨I.point J.left, I.width * J.width, mul_pos I.pos J.pos⟩

def send (y : ℝ) : ℝ := J.point ((y-I.left)/I.width)

@[simp] theorem send_point (x : ℝ) : I.send J (I.point x) = J.point x := by
  unfold send point
  have := I.pos
  field_simp
  <;> ring

theorem point_injective : Function.Injective I.point := by
  intro x y h
  exact mul_left_cancel₀ I.pos.ne' (add_left_cancel h : I.width * x = I.width * y)

theorem point_mem {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    I.point x ∈ I.body :=
  ⟨le_add_of_nonneg_right (mul_nonneg I.pos.le hx.1),
    add_le_add_right (mul_le_of_le_one_right I.pos.le hx.2) _⟩

theorem point_unit (hI : I.Inside) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    I.point x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨hI.1.trans (I.point_mem hx).1, (I.point_mem hx).2.trans hI.2⟩

theorem point_mono : StrictMono I.point :=
  fun _ _ h ↦ add_lt_add_right (mul_lt_mul_of_pos_left h I.pos) _

theorem send_mono : StrictMono (I.send J) :=
  fun _ _ h ↦ J.point_mono ((div_lt_div_iff_of_pos_right I.pos).mpr (sub_lt_sub_right h _))

theorem mem_enlarged {y : ℝ} (h : y ∈ I.body) : y ∈ I.enlarged := by
  show I.lower ≤ y ∧ y ≤ I.upper
  unfold lower upper
  change I.left ≤ y ∧ y ≤ I.left + I.width at h
  constructor <;> linarith [I.pos]

theorem Separated.disjoint {I J : Beam} (h : I.Separated J) :
    Disjoint I.enlarged J.enlarged := by
  refine Set.disjoint_left.mpr fun x hx hy ↦ ?_
  rcases h with h|h
  · exact (not_le.mpr h) (hy.1.trans hx.2)
  · exact (not_le.mpr h) (hx.1.trans hy.2)

theorem Separated.ne {I J : Beam} (h : I.Separated J) {x y : ℝ}
    (hx : x ∈ I.body) (hy : y ∈ J.body) : x ≠ y := by
  intro he
  subst y
  exact Set.disjoint_left.mp h.disjoint (I.mem_enlarged hx) (J.mem_enlarged hy)

@[simp] theorem sub_point (x : ℝ) : (I.sub J).point x = I.point (J.point x) := by
  simp only [sub,point]
  ring

theorem sub_inside (hi : I.Inside) (hj : J.Inside) : (I.sub J).Inside := by
  have hlo := mul_nonneg I.pos.le hj.1
  have hhi := mul_le_of_le_one_right I.pos.le hj.2
  simp only [Inside,sub,point]
  constructor <;> linarith [hi.1,hi.2]

theorem lower_sub (h : J.Inside) : I.lower ≤ (I.sub J).lower := by
  have h₀ := mul_nonneg I.pos.le h.1
  have h₁ := mul_le_of_le_one_right I.pos.le h.2
  simp only [lower,sub,point]
  linarith

theorem upper_sub (h : J.Inside) : (I.sub J).upper ≤ I.upper := by
  have h₀ := mul_nonneg I.pos.le h.1
  have h₁ := mul_le_of_le_one_right I.pos.le h.2
  simp only [upper,sub,point]
  linarith

theorem Separated.restrict {I J K L : Beam} (h : I.Separated J)
    (hk : K.Inside) (hl : L.Inside) : (I.sub K).Separated (J.sub L) := by
  rcases h with h|h
  · exact Or.inl ((I.upper_sub K hk).trans_lt (h.trans_le (J.lower_sub L hl)))
  · exact Or.inr ((J.upper_sub L hl).trans_lt (h.trans_le (I.lower_sub K hk)))

theorem sub_separated {J K : Beam} (h : J.Separated K) :
    (I.sub J).Separated (I.sub K) := by
  have hu (L : Beam) : (I.sub L).upper = I.point L.upper := by
    simp only [sub,point,upper]
    ring
  have hl (L : Beam) : (I.sub L).lower = I.point L.lower := by
    simp only [sub,point,lower]
    ring
  unfold Separated
  rw [hu,hu,hl,hl]
  exact h.imp (fun h ↦ I.point_mono h) (fun h ↦ I.point_mono h)

theorem separated_of_gap (h : I.left + I.width + max I.width J.width ≤ J.left) :
    I.Separated J := by
  left
  unfold upper lower
  linarith [le_max_left I.width J.width, le_max_right I.width J.width, I.pos]

end Beam

/-- The j-th head slot, where n = j-1. -/
def slot (n : ℕ) : Beam :=
  ⟨(1/4:ℝ)^(n+1), (1/4:ℝ)^(n+1), by positivity⟩

theorem slot_inside (n : ℕ) : (slot n).Inside := by
  have h := pow_le_pow_of_le_one (show 0 ≤ (1/4:ℝ) by norm_num)
    (show (1/4:ℝ) ≤ 1 by norm_num) (show 1 ≤ n+1 by omega)
  simp only [Beam.Inside,slot]
  exact ⟨by positivity,by linarith⟩

theorem slot_before {m n : ℕ} (h : m < n) : (slot n).upper < (slot m).lower := by
  have ht := pow_le_pow_of_le_one (show 0 ≤ (1/4:ℝ) by norm_num)
    (show (1/4:ℝ) ≤ 1 by norm_num) (show m+1+1 ≤ n+1 by omega)
  rw [pow_succ _ (m+1)] at ht
  simp only [Beam.upper, Beam.lower, slot]
  linarith [show 0 < (1/4 : ℝ)^(m+1) by positivity]

theorem slot_separated {m n : ℕ} (h : m ≠ n) : (slot m).Separated (slot n) :=
  (lt_or_gt_of_ne h).symm.imp (fun hh ↦ slot_before hh) (fun hh ↦ slot_before hh)

/-- The physical state interval, with labels numbered from zero. -/
def stateSlot (ρ : ℝ) (hρ : 0 < ρ) (q : ℕ) : Beam :=
  ⟨4 * ((q : ℝ)+1) * ρ,ρ,hρ⟩

theorem state_before {ρ : ℝ} (hρ : 0 < ρ) {p q : ℕ} (h : p < q) :
    (stateSlot ρ hρ p).upper < (stateSlot ρ hρ q).lower := by
  have hp : (p : ℝ) + 1 ≤ q := by exact_mod_cast h
  have ht := mul_le_mul_of_nonneg_right hp hρ.le
  simp only [stateSlot, Beam.upper, Beam.lower]
  linarith

theorem state_separated {ρ : ℝ} (hρ : 0 < ρ) {p q : ℕ} (h : p ≠ q) :
    (stateSlot ρ hρ p).Separated (stateSlot ρ hρ q) :=
  (lt_or_gt_of_ne h).imp (fun hh ↦ state_before hρ hh) (fun hh ↦ state_before hρ hh)

end Billiards.Coding
