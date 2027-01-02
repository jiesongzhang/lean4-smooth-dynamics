module

public import Billiards.Intervals

/-!
# Packing the prescribed beams

Use the total length of disjoint beams, without a loss depending on the
number of teeth at any one scale. This gives a summable majorant for
the corrections in the smooth gluing argument.
-/

@[expose] public section
noncomputable section
namespace Billiards.Coding

namespace Beam

theorem precedes_of_ordered {I J : Beam} (sep : I.Separated J) (h : I.left ≤ J.left) :
    I.left + I.width ≤ J.left := by
  unfold Separated upper lower at sep
  rcases sep with h'|h' <;> linarith [I.pos,J.pos]

variable {ι : Type*} (B : ι → Beam)

theorem sum_width (sep : ∀ ⦃i j⦄, i ≠ j → (B i).Separated (B j))
    (s : Finset ι) (a b : ℝ) (hab : a ≤ b)
    (ha : ∀ i ∈ s, a ≤ (B i).left)
    (hb : ∀ i ∈ s, (B i).left + (B i).width ≤ b) :
    ∑ i ∈ s, (B i).width ≤ b - a := by
  classical
  induction s using Finset.strongInductionOn generalizing b with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with hs|hs
    · simpa [hs] using sub_nonneg.mpr hab
    obtain ⟨j,hj,hmax⟩ := s.exists_max_image (fun i ↦ (B i).left) hs
    have ht : ∀ i ∈ s.erase j, (B i).left + (B i).width ≤ (B j).left := by
      intro i hi
      obtain ⟨hne,hi'⟩ := Finset.mem_erase.mp hi
      exact precedes_of_ordered (sep hne) (hmax i hi')
    have hr := ih (s.erase j) (Finset.erase_ssubset hj) (B j).left (ha j hj)
      (fun i hi ↦ ha i (Finset.mem_of_mem_erase hi)) ht
    rw [← Finset.add_sum_erase s _ hj]
    linarith [hb j hj]

theorem summable_width (sep : ∀ ⦃i j⦄, i ≠ j → (B i).Separated (B j))
    (a b : ℝ) (hab : a ≤ b)
    (ha : ∀ i, a ≤ (B i).left) (hb : ∀ i, (B i).left + (B i).width ≤ b) :
    Summable (fun i ↦ (B i).width) :=
  summable_of_sum_le (fun i ↦ (B i).pos.le)
    (fun s ↦ sum_width B sep s a b hab (fun i _ ↦ ha i) (fun i _ ↦ hb i))

theorem tsum_width_le (sep : ∀ ⦃i j⦄, i ≠ j → (B i).Separated (B j))
    (a b : ℝ) (hab : a ≤ b)
    (ha : ∀ i, a ≤ (B i).left) (hb : ∀ i, (B i).left + (B i).width ≤ b) :
    ∑' i, (B i).width ≤ b-a :=
  Real.tsum_le_of_sum_le (fun i ↦ (B i).pos.le)
    (fun s ↦ sum_width B sep s a b hab (fun i _ ↦ ha i) (fun i _ ↦ hb i))

end Beam
end Billiards.Coding
