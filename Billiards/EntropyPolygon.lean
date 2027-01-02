module

public import Billiards.EntropySection
public import Billiards.RestartFlowPolygon

/-! # The polygon delivered by a served pair of heights -/

@[expose] public section

noncomputable section
namespace Billiards.Entropy

open Billiards.Optics Billiards.Flow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {δ : ℝ} {f : Frame E} (S : SideCurves f δ) (d : ℕ) (y z : ℝ)
  (hy : y ∈ Set.Ioo (-δ) δ) (hz : z ∈ Set.Ioo (-δ) δ)

theorem positions_left : positions S d y z hy hz 0 = S.L y := by
  simp [positions, phase, ports, Frame.ports, Endpoint.near]

theorem positions_right : positions S d y z hy hz (d+2) = S.R z := by
  simp [positions, phase, ports, Frame.ports, Endpoint.near]

theorem positions_cap (i : ℕ) (hi : i ≤ d) :
    positions S d y z hy hz (i+1) =
      f.vertical.impact S.radius ((ports S y z hy hz).chain S.small d) i :=
  phase_cap (ports S y z hy hz).A (ports S y z hy hz).B (-f.H) i hi

theorem cap_location (i : ℕ) (hi : i ≤ d) :
    ‖positions S d y z hy hz (i+1) - f.V‖ ≤ 1/64 ∨
      ‖positions S d y z hy hz (i+1) + f.V‖ ≤ 1/64 := by
  let p := ports S y z hy hz
  have h : ‖S.radius • p.chain S.small d i‖ ≤ 1/64 := by
    rw [norm_smul, Real.norm_eq_abs, (p.solved S.small d).unit S.small, mul_one]
    linarith [S.small]
  rw [positions_cap S d y z hy hz i hi, Axis.impact]
  by_cases h' : (i : ℤ) % 2 = 0
  · left
    rw [Axis.alt, ite_eq_left h']
    change ‖f.V + S.radius • p.chain S.small d i - f.V‖ ≤ 1/64
    rwa [add_sub_cancel_left]
  · right
    rw [Axis.alt, ite_eq_right h', Axis.opp_vec]
    change ‖-f.V + S.radius • p.chain S.small d i + f.V‖ ≤ 1/64
    rwa [add_comm (-f.V), add_assoc, neg_add_cancel, add_zero]

theorem positions_direction (hd : d%2 = 1) (i : ℕ) (hi : i < d+2) :
    let p := ports S y z hy hz
    outgoing f (positions S d y z hy hz) (d+2) i =
      (phase p.A p.B S.radius d (p.chain S.small d) (-f.H) i).2 := by
  rw [outgoing, ite_eq_right hi.ne]
  exact (phase_direction (ports S y z hy hz).A (ports S y z hy hz).B (-f.H) hd i hi).symm

namespace Installed

variable {S d y z} {O : Oval E} (H : Installed S O)
include H

theorem polygon_reflects (hd : d%2 = 1)
    (hy : y ∈ Set.Ioo (-δ) δ) (hz : z ∈ Set.Ioo (-δ) δ)
    (beam : Served S d y z) (i : ℕ) (hi : i ≤ d+2) :
    let P := positions S d y z hy hz
    bounce (incoming f P i) (O.normal (P i)) = outgoing f P (d+2) i := by
  let p := ports S y z hy hz
  obtain ⟨ha, hb⟩ := H.beam_normals p hd hy hz rfl rfl beam
  dsimp only
  by_cases first : i = 0
  · subst i
    rw [incoming, ite_eq_left rfl, outgoing, ite_eq_right (by omega : 0 ≠ d+2),
      positions_left, positions_cap S d y z hy hz 0 (by omega), Nat.cast_zero]
    change bounce (-f.H) (O.normal p.A.pt) =
      dir (f.vertical.impact S.radius (p.chain S.small d) 0 - p.A.pt)
    rw [ha, ← p.u_eq S.small d]
    exact (f.side_reflections (p.u_forward S.small d) (p.u_unit S.small d)).1
  by_cases last : i = d+2
  · subst i
    rw [incoming, ite_eq_right first, outgoing, ite_eq_left rfl, positions_right,
      show d+2-1 = d+1 by omega, positions_cap S d y z hy hz d le_rfl]
    change bounce (dir (p.B.pt - f.vertical.impact S.radius (p.chain S.small d) d))
      (O.normal p.B.pt) = -f.H
    rw [hb, ← p.w_eq S.small d hd]
    exact (f.side_reflections (p.w_forward S.small d) (p.w_unit S.small d)).2.1
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero first
  have hj : j ≤ d := by omega
  rw [incoming, ite_eq_right first, show j.succ - 1 = j by omega,
    positions_direction S d y z hy hz hd (j+1) (by omega)]
  have incomingEq := phase_direction (ρ := S.radius) (x := p.chain S.small d)
    p.A p.B (-f.H) hd j (by omega)
  change bounce (dir (positions S d y z hy hz (j+1) - positions S d y z hy hz j))
    (O.normal (positions S d y z hy hz (j+1))) =
    (phase p.A p.B S.radius d (p.chain S.small d) (-f.H) (j+1)).2
  have hv : dir (positions S d y z hy hz (j+1) - positions S d y z hy hz j) =
      (phase p.A p.B S.radius d (p.chain S.small d) (-f.H) j).2 := incomingEq.symm
  rw [hv, positions_cap S d y z hy hz j hj, (H.cap_normal p hd j).2]
  exact phase_bounce p.A p.B (-f.H) hd S.small (p.solved S.small d) j hj

theorem polygon (hd : d%2 = 1)
    (hy : y ∈ Set.Ioo (-δ) δ) (hz : z ∈ Set.Ioo (-δ) δ)
    (beam : Served S d y z) :
    Polygon O f (d+2) y z (positions S d y z hy hz) := by
  let p := ports S y z hy hz
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, H.polygon_reflects hd hy hz beam⟩
  · rw [positions_left]
    exact H.left_coord hy
  · rw [positions_right]
    exact H.right_coord hz
  · intro i hi hj
    cases i with
    | zero => omega
    | succ j => exact cap_location S d y z hy hz j (by omega)
  · intro i hi
    by_cases he : i = d+2
    · rw [he, positions_right]
      exact (H.right z hz).1
    cases i with
    | zero =>
      rw [positions_left]
      exact (H.left y hy).1
    | succ j =>
      rw [positions_cap S d y z hy hz j (by omega)]
      exact (H.cap_normal p hd j).1
  · intro i hi
    exact phase_chord_lower p.A p.B (-f.H) hd S.small (p.solved S.small d) i hi

end Installed
end Billiards.Entropy
