module

public import Billiards.EntropySection
public import Billiards.Simulation

/-!
# The detector lies strictly inside the physical table

At every eligible height the closed horizontal slice of the testing strip
lies inside the open chord between the sides. This applies to the entire
closure of any state window whose enlarged height interval fits.
-/

@[expose] public section

noncomputable section
namespace Billiards.Entropy.Installed

open Billiards.Coding Billiards.Optics
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {f : Frame E} {δ : ℝ} {S : SideCurves f δ} {O : Oval E}
  (H : Installed S O)
include H

/-- The side neighborhoods already force the required height bound. -/
theorem height_bound : δ ≤ 1/64 := by
  by_contra! h
  let y := (δ + 1/64) / 2
  have hy : y ∈ Set.Ioo (-δ) δ := by unfold y; constructor <;> linarith
  have a := (abs_le.mp (abs_real_inner_le_norm (S.L y - -f.H) f.V)).2
  rw [inner_sub_left, inner_neg_left, f.orth, (H.left y hy).2, f.v_unit] at a
  have b := S.nearL y hy
  have c : 1/64 < y := by unfold y; linarith
  linarith

theorem strip_inside {x y : ℝ} (hx : x ∈ Set.Icc (7/16:ℝ) (9/16))
    (hy : y ∈ Set.Ioo (-δ) δ) : f.coord x y ∈ _root_.interior O.body := by
  obtain ⟨a, ha, hL⟩ := H.left_coord hy
  obtain ⟨b, hb, hR⟩ := H.right_coord hy
  have hl := O.boundary_inside (H.left y hy).1
  have hr := O.boundary_inside (H.right y hy).1
  apply O.strict.openSegment_subset hl hr (H.cross hy).1
  have h : 0 < b-a := by linarith
  let t := (x-a)/(b-a)
  have ht : 0 < t := div_pos (by linarith [hx.1]) h
  have ht' : t < 1 := (div_lt_one h).mpr (by linarith [hx.2])
  have eq : (1-t)*a + t*b = x := by unfold t; field_simp; ring
  refine ⟨1-t, t, sub_pos.mpr ht', ht, by ring, ?_⟩
  rw [hL, hR, Frame.coord, Frame.coord, Frame.coord, smul_add, smul_add,
    smul_smul, smul_smul, smul_smul, smul_smul, add_add_add_comm,
    ← add_smul, ← add_smul, eq, show (1-t)*y + t*y = y by ring]

theorem window_inside (I : Beam) (hi : I.enlarged ⊆ Set.Ioo (-δ) δ) :
    IsCompact (closure (window I)) ∧
      ∀ p ∈ closure (window I), f.coord p.1 p.2 ∈ _root_.interior O.body := by
  have h : window I ⊆ Set.Icc (7/16:ℝ) (9/16) ×ˢ Set.Icc I.lower I.upper :=
    fun _ hp => ⟨Set.Ioo_subset_Icc_self hp.1, Set.Ioo_subset_Icc_self hp.2⟩
  have h' := closure_minimal h (isClosed_Icc.prod isClosed_Icc)
  exact ⟨(isCompact_Icc.prod isCompact_Icc).of_isClosed_subset isClosed_closure h',
    fun p hp => H.strip_inside (h' hp).1 (hi (h' hp).2)⟩

end Billiards.Entropy.Installed
