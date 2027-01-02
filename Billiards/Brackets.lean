module

public import Billiards.Search

/-!
# Finding a positive level crossing from strict inequalities

The field values are tested only at dyadic radii. A bracket spans two
grid spacings, so every positive radius has a strict bracket even if it
is itself a grid point.
-/

@[expose] public section
namespace Billiards.Effective

def node (k n : ℕ) : Number := (k,0,n)

theorem real_node (k n : ℕ) : real (node k n) = k * step n := by
  simp [real,node,step]

theorem bracket {r : ℝ} (hr : 0 < r) (n : ℕ) :
    ∃ k : ℕ, real (node k n) < r ∧ r < real (node (k+2) n) := by
  have hp := step_pos n
  let m := ⌊r / step n⌋₊
  have he : (m:ℝ) ≤ r / step n := Nat.floor_le (by positivity)
  have hf : r / step n < (m:ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨m-1,?_⟩
  rw [real_node,real_node,← lt_div_iff₀ hp,← div_lt_iff₀ hp]
  by_cases h : m = 0
  · rw [h] at hf ⊢
    have := div_pos hr hp
    norm_num
    constructor <;> linarith
  · have hm : 1 ≤ m := by omega
    rw [Nat.cast_add,Nat.cast_sub hm]
    push_cast
    constructor <;> linarith

theorem middle {k n : ℕ} {r : ℝ}
    (hl : real (node k n) < r) (hh : r < real (node (k+2) n)) :
    ‖real (node (k+1) n) - r‖ ≤ step n := by
  rw [real_node] at hl hh
  rw [real_node,Real.norm_eq_abs,abs_le]
  push_cast at hh ⊢
  constructor <;> linarith

variable {X : Type} [Primcodable X]

theorem crossing {r : X → ℝ} (hr : ∀ x, 0 < r x) (F : X → ℝ → ℝ)
    (hl : ∀ x t, 0 ≤ t → (F x t < 1 ↔ t < r x))
    (hh : ∀ x t, 0 ≤ t → (1 < F x t ↔ r x < t))
    (h : Names (fun z : X × Number ↦ F z.1 (real z.2))) : Names r := by
  let pointAt (j : ℕ) (z : (X × ℕ) × ℕ) := (z.1.1,node (z.2+j) z.1.2)
  have hp (j : ℕ) : Computable (pointAt j) :=
    (Computable.fst.comp Computable.fst).pair
      ((Primrec.nat_add.to_comp.comp Computable.snd (Computable.const j)).pair
        ((Computable.const 0).pair (Computable.snd.comp Computable.fst)))
  have hc : Names (fun _ : (X × ℕ) × ℕ ↦ (1:ℝ)) := by
    have h₁ : Names (fun _ : (X × ℕ) × ℕ ↦ real (1,0,0)) :=
      Names.dyadic (Computable.const ((1,0,0) : Number))
    simpa [real] using h₁
  have hu := hc.sub (h.reindex (hp 0))
  have hv := (h.reindex (hp 2)).sub hc
  have hn (k n : ℕ) : 0 ≤ real (node k n) := by
    rw [real_node]
    exact mul_nonneg (Nat.cast_nonneg _) (step_pos _).le
  have hs (z : X × ℕ) : ∃ k : ℕ,
      0 < 1 - F z.1 (real (node k z.2)) ∧ 0 < F z.1 (real (node (k+2) z.2)) - 1 := by
    obtain ⟨k,h₁,h₂⟩ := bracket (hr z.1) z.2
    exact ⟨k,sub_pos.mpr ((hl _ _ (hn _ _)).mpr h₁),sub_pos.mpr ((hh _ _ (hn _ _)).mpr h₂)⟩
  obtain ⟨g,hg,he⟩ := choose_positive hu hv hs
  refine ⟨fun z ↦ node (g z+1) z.2,(Computable.succ.comp hg).pair
    ((Computable.const 0).pair Computable.snd),?_⟩
  intro x n
  obtain ⟨h₁,h₂⟩ := he (x,n)
  exact middle ((hl x _ (hn _ _)).mp (sub_pos.mp h₁)) ((hh x _ (hn _ _)).mp (sub_pos.mp h₂))

end Billiards.Effective
