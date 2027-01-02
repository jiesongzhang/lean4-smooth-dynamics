module

public import Billiards.EntropyPortions
public import Billiards.EntropyReflection

/-! # The interior section and the vertices of an individual return -/

@[expose] public section

noncomputable section
namespace Billiards.Entropy

open Billiards.Optics
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {δ : ℝ} {f : Frame E}

namespace Installed

variable {S : SideCurves f δ} {O : Oval E} (H : Installed S O)
  {y : ℝ}
include H

theorem left_coord (hy : y ∈ Set.Ioo (-δ) δ) :
    ∃ a : ℝ, a ≤ -3/4 ∧ S.L y = f.coord a y := by
  have h := (le_abs_self _).trans (abs_real_inner_le_norm (S.L y - -f.H) f.H)
  rw [inner_sub_left, inner_neg_left, real_inner_self_eq_norm_sq, f.h_unit] at h
  refine ⟨⟪S.L y,f.H⟫_ℝ, by linarith [S.nearL y hy], ?_⟩
  have hc := H.plane (S.L y)
  rw [(H.left y hy).2] at hc
  exact hc

theorem right_coord (hy : y ∈ Set.Ioo (-δ) δ) :
    ∃ a : ℝ, 3/4 ≤ a ∧ S.R y = f.coord a y := by
  have h := (neg_le_abs _).trans (abs_real_inner_le_norm (S.R y - f.H) f.H)
  rw [inner_sub_left, real_inner_self_eq_norm_sq, f.h_unit] at h
  refine ⟨⟪S.R y,f.H⟫_ℝ, by linarith [S.nearR y hy], ?_⟩
  have hc := H.plane (S.R y)
  rw [(H.right y hy).2] at hc
  exact hc

theorem interior (y : ℝ) (hy : y ∈ Set.Ioo (-δ) δ) :
    f.coord (1/2) y ∈ interior O.body := by
  obtain ⟨a, ha, hL⟩ := H.left_coord hy
  obtain ⟨b, hb, hR⟩ := H.right_coord hy
  have hl := O.boundary_inside (H.left y hy).1
  have hr := O.boundary_inside (H.right y hy).1
  apply O.strict.openSegment_subset hl hr (H.cross hy).1
  have h : 0 < b-a := by linarith
  let t := ((1:ℝ)/2-a)/(b-a)
  have ht : 0 < t := div_pos (by linarith) h
  have ht' : t < 1 := (div_lt_one h).mpr (by linarith)
  have eq : (1-t)*a + t*b = 1/2 := by unfold t; field_simp; ring
  refine ⟨1-t, t, sub_pos.mpr ht', ht, by ring, ?_⟩
  rw [hL, hR, Frame.coord, Frame.coord, Frame.coord, smul_add, smul_add,
    smul_smul, smul_smul, smul_smul, smul_smul, add_add_add_comm,
    ← add_smul, ← add_smul, eq, show (1-t)*y + t*y = y by ring]

end Installed

variable [CompleteSpace E] (S : SideCurves f δ) (d : ℕ) (y z : ℝ)
  (hy : y ∈ Set.Ioo (-δ) δ) (hz : z ∈ Set.Ioo (-δ) δ)

def ports : Frame.Ports f :=
  f.ports (S.L y) (S.R z) (S.nearL y hy) (S.nearR z hz)

def positions (i : ℕ) : E :=
  let p := ports S y z hy hz
  (phase p.A p.B S.radius d (p.chain S.small d) (-f.H) i).1

theorem positions_lipschitz {y' z' : ℝ} (hy' : y' ∈ Set.Ioo (-δ) δ)
    (hz' : z' ∈ Set.Ioo (-δ) δ) (i : ℕ) :
    ‖positions S d y z hy hz i - positions S d y' z' hy' hz' i‖ ≤
      5 * (‖S.L y - S.L y'‖ + ‖S.R z - S.R z'‖) := by
  let p := ports S y z hy hz
  let q := ports S y' z' hy' hz'
  have h := phase_stability p.A q.A p.B q.B S.small
    (p.solved S.small d) (q.solved S.small d) (-f.H) i
  rw [Prod.dist_eq, max_le_iff] at h
  rw [← dist_eq_norm]
  exact h.1

end Billiards.Entropy
