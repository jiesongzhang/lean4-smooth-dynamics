module

public import Billiards.RestartAnalyticSegment
public import Billiards.RestartFlowInstalled

/-!
# The section used for the smooth computation

The segment of height less than δ on x = 1/2 is a planar section
whenever it lies inside the oval. Its launch direction is transverse.
-/

@[expose] public section

noncomputable section
namespace Billiards.AnalyticObstruction

open Entropy Optics Billiards.Flow
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {O : Oval E} {δ : ℝ} {f : Frame E}

def windowSection (f : Frame E) (δ : ℝ) : Section E where
  normal := f.H
  cut := 1/2
  patch := {x | Y f x ∈ Set.Ioo (-δ) δ}
  openPatch := isOpen_Ioo.preimage (show Continuous (Y f) by unfold Y; fun_prop)

theorem onWindow {y : ℝ} (hy : y ∈ Set.Ioo (-δ) δ) :
    (windowSection f δ).onLine (f.coord (1/2) y) := by
  change X f (f.coord (1/2) y) = 1/2 ∧ Y f (f.coord (1/2) y) ∈ Set.Ioo (-δ) δ
  rw [X_coord, Y_coord]
  exact ⟨rfl,hy⟩

theorem normal_launch (f : Frame E) (δ : ℝ) :
    (windowSection f δ).transverse (-f.H) := by
  change ⟪-f.H,f.H⟫_ℝ ≠ 0
  simp [inner_neg_left, real_inner_self_eq_norm_sq, f.h_unit]

def windowSegment (full : Full f) (hδ : 0 < δ)
    (inside : ∀ y ∈ Set.Ioo (-δ) δ, f.coord (1/2) y ∈ interior O.body) :
    Segment O where
  S := windowSection f δ
  a := f.coord (1/2) 0
  b := f.V
  origin := onWindow ⟨neg_lt_zero.mpr hδ,hδ⟩
  orth := (real_inner_comm _ _).trans f.orth
  nonzero := norm_ne_zero_iff.mp (by rw [f.v_unit]; norm_num)
  full := by
    intro q hq
    change ⟪q,f.H⟫_ℝ = 1/2 at hq
    refine ⟨⟪q,f.V⟫_ℝ, ?_⟩
    have e := full q
    rw [hq] at e
    rw [Frame.coord, zero_smul, add_zero]
    exact e
  inside := by
    intro q hq
    have e := full q
    rw [show ⟪q,f.H⟫_ℝ = 1/2 from hq.1] at e
    exact e.symm ▸ inside (Y f q) hq.2

end Billiards.AnalyticObstruction
