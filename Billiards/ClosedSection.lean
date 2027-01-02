module

public import Billiards.RestartFlowWindow

/-! # The endpoints of the launch segment also lie in the open table -/

@[expose] public section
noncomputable section
namespace Billiards.Entropy.Installed
open Optics Set
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {f : Frame E} {O : Oval E} {δ : ℝ} {S : SideCurves f δ}

theorem closed_section (H : Installed S O) {y : ℝ} (hy : y ∈ Icc (-δ) δ) :
    f.coord (1/2) y ∈ _root_.interior O.body := by
  have ha : f.V ∈ O.body := by
    simpa [Axis.alt,Frame.vertical] using H.circular.center_mem H.positive 0
  have hb : -f.V ∈ O.body := by
    simpa [Axis.alt,Axis.opp,Frame.vertical] using H.circular.center_mem H.positive 1
  have hc : (16*y) • f.V ∈ O.body := by
    have ha' : 0 ≤ (1+16*y)/2 := by linarith [H.height_bound,hy.1]
    have hb' : 0 ≤ (1-16*y)/2 := by linarith [H.height_bound,hy.2]
    have hm := O.strict.convex ha hb ha' hb' (by ring)
    rwa [smul_neg,← sub_eq_add_neg,← sub_smul,
      show (1+16*y)/2 - (1-16*y)/2 = 16*y by ring] at hm
  have hk : f.coord (8/15) 0 ∈ O.body := interior_subset (H.strip_inside
    (show (8:ℝ)/15 ∈ Icc (7/16:ℝ) (9/16) by constructor <;> norm_num)
    (show (0:ℝ) ∈ Ioo (-δ) δ from ⟨neg_neg_of_pos S.positive,S.positive⟩))
  have hn : f.coord (8/15) 0 ≠ (16*y) • f.V := by
    intro e
    have he := congrArg (fun a ↦ ⟪a,f.H⟫_ℝ) e
    simp only [f.coord_h,real_inner_smul_left,real_inner_comm f.H f.V,f.orth,mul_zero] at he
    norm_num at he
  refine O.strict.openSegment_subset hk hc hn ⟨(15:ℝ)/16,1/16,by norm_num,by norm_num,
    by norm_num,?_⟩
  rw [Frame.coord,zero_smul,add_zero,Frame.coord,smul_smul,smul_smul]
  congr 2 <;> ring

end Billiards.Entropy.Installed
