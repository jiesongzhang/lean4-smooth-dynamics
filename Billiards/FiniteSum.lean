module

public import Billiards.RealNames

/-!
# Summing a computably varying finite number of lengths
-/

@[expose] public section
namespace Billiards.Effective

def partialSum (v : ℕ → Number) : ℕ → Number
  | 0 => (0,0,0)
  | i+1 => add (partialSum v i) (v i)

theorem real_partialSum (v : ℕ → Number) (k : ℕ) :
    real (partialSum v k) = ∑ i ∈ Finset.range k, real (v i) := by
  induction k with
  | zero => simp [real,partialSum]
  | succ k ih => rw [partialSum,real_add,ih,Finset.sum_range_succ]

variable {X : Type} [Primcodable X] {m : X → ℕ}

theorem partialSum_comp {v : X → ℕ → Number}
    (hv : Computable₂ v) (hm : Computable m) :
    Computable (fun z ↦ partialSum (v z) (m z)) := by
  have hs : Computable₂ (fun z : X ↦ fun u : ℕ × Number ↦ add u.2 (v z u.1)) :=
    (add_comp (Computable.snd.comp Computable.snd)
      (hv.comp Computable.fst (Computable.fst.comp Computable.snd))).to₂
  apply (Computable.nat_rec hm (Computable.const ((0,0,0) : Number)) hs).of_eq
  intro z
  induction m z with
  | zero => rfl
  | succ i ih =>
    simp only [ih,partialSum]

theorem sum_accuracy (k n : ℕ) (v : ℕ → Number) (g : ℕ → ℝ)
    (h : ∀ i < k, ‖real (v i) - g i‖ ≤ step (k+n)) :
    ‖real (partialSum v k) - ∑ i ∈ Finset.range k, g i‖ ≤ step n := by
  rw [real_partialSum,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i hi ↦ h i (Finset.mem_range.mp hi))).trans ?_)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (show (k:ℝ) ≤ 2^k by
    exact_mod_cast (Nat.lt_two_pow_self (n := k)).le) (step_pos _).le).trans_eq
      (lipschitz_budget k n)

theorem Names.sum {g : X × ℕ → ℝ} (hg : Names g) (hm : Computable m) :
    Names (fun x ↦ ∑ i ∈ Finset.range (m x), g (x,i)) := by
  obtain ⟨P,hP,he⟩ := hg
  let v (z : X × ℕ) (i : ℕ) := P ((z.1,i),m z.1+z.2)
  have hv : Computable₂ v := by
    have hx : Computable (fun u : (X × ℕ) × ℕ ↦ u.1.1) :=
      Computable.fst.comp Computable.fst
    exact (hP.comp ((hx.pair Computable.snd).pair
      (Primrec.nat_add.to_comp.comp (hm.comp hx) (Computable.snd.comp Computable.fst)))).to₂
  refine ⟨fun z ↦ partialSum (v z) (m z.1),partialSum_comp hv (hm.comp Computable.fst),?_⟩
  intro x n
  exact sum_accuracy (m x) n (v (x,n)) (fun i ↦ g (x,i)) (fun i _ ↦ he _ _)

end Billiards.Effective
