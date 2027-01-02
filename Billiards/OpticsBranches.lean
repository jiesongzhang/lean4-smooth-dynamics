module

public import Billiards.OpticsSupply
public import Billiards.OpticsComplexPaired

@[expose] public section

/-!
# The error disks for a whole matching

The branch parameters come from the two given intervals. The proof
works before the depth M is chosen for simultaneous smooth insertion.
-/

noncomputable section

open Set

namespace Billiards.Optics.CRow

theorem interval_fits {δ : ℝ} (I : Coding.Beam) (h : I.enlarged ⊆ Ioo (-δ) δ) :
    |I.left| ≤ δ ∧ |I.width| ≤ 2*δ := by
  have hlo := h (I.mem_enlarged (show I.left ∈ I.body from
    left_mem_Icc.mpr (by linarith [I.pos])))
  have hhi := h (I.mem_enlarged (show I.left + I.width ∈ I.body from
    right_mem_Icc.mpr (by linarith [I.pos])))
  exact ⟨(abs_lt.mpr hlo).le, by rw [abs_of_pos I.pos]; linarith [hlo.1,hhi.2]⟩

variable {ε L : ℝ} {δ : ℝ}

theorem sizes {I J : Coding.Beam} (hδ : 2*δ ≤ size ε L)
    (hi : I.enlarged ⊆ Ioo (-δ) δ) (hj : J.enlarged ⊆ Ioo (-δ) δ) :
    ‖(I.left,J.left)‖ ≤ size ε L ∧ ‖(I.width,J.width)‖ ≤ size ε L := by
  obtain ⟨hl,hw⟩ := interval_fits I hi
  obtain ⟨hr,hv⟩ := interval_fits J hj
  have hd : 0 ≤ δ := (abs_nonneg _).trans hl
  constructor <;> rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs] <;> apply max_le
  · exact hl.trans (by linarith)
  · exact hr.trans (by linarith)
  · exact hw.trans hδ
  · exact hv.trans hδ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : Frame E} {ρ : ℝ} {hr : |ρ| ≤ (1:ℝ)/1024} {A B : ℝ → ℝ}

theorem Planar.branches (h : Planar f) (H : Scope ε L)
    (ha : f.Reference hr A B) (hs : |ρ| < ε) (hδ : 2*δ ≤ size ε L)
    {ι : Type} (W : Coding.Matching ι)
    (hw : ∀ i, (W.src i).enlarged ⊆ Ioo (-δ) δ ∧ (W.dst i).enlarged ⊆ Ioo (-δ) δ)
    (l : ι → ℕ) (M : ℕ) (hM : 1 ≤ M) :
    Branches f ρ A B (constant ε L) W l M := by
  have hu (i : ι) := sizes hδ (hw i).1 (hw i).2
  have ht : size ε L ≤ (1:ℝ)/4096 := min_le_left _ _
  let I : ι → SmallBeams := fun i =>
    ⟨((W.src i).left,(W.dst i).left), ((W.src i).width,(W.dst i).width),
      (hu i).1.trans ht,(hu i).2.trans ht,(W.src i).pos,(W.dst i).pos⟩
  have hf (i : ι) := H.fits ha (I i) (hu i).1 (hu i).2
  let d (i : ι) := 2*(M+(l i)^2)-1
  have hd (i : ι) : d i%2 = 1 := by unfold d; omega
  have he (i : ι) : d i + 1 = 2*(M+(l i)^2) := by unfold d; omega
  choose F G hdisk hbeam using fun i => h.beam_disks hr H ha hs (I i) (hf i) (hd i)
  refine ⟨F,G,⟨by linarith [H.one_le],?_,?_⟩,?_⟩
  · intro i
    have hx : constant ε L * ((W.src i).width+(W.dst i).width) ≤ ε/32 :=
      (hf i).width
    linarith [H.small]
  · intro i
    rw [← he i]
    exact hdisk i
  · intro i
    exact ⟨ha.window (I i),rfl,rfl,hbeam i⟩

end Billiards.Optics.CRow
