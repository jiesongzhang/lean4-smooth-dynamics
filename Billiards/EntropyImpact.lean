module

public import Billiards.EntropyFlights
public import Billiards.EntropyChord
public import Billiards.RestartFlowMotion

/-! # One step of the actual billiard from a nontangent collision -/

@[expose] public section

namespace Billiards.Entropy.Oval

open Billiards.Optics Billiards.Flow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (O : Oval E)

theorem impact {z : E × E} (hz : z ∈ O.phases) :
    Impact O z (flightTime O.collision z) (O.collision z) := by
  obtain ⟨⟨p,q⟩, hpq, rfl⟩ := hz
  have hne : q ≠ p := O.chord_ne hpq
  have hp : p ∈ frontier O.body := hpq.1.1
  have hq : q ∈ frontier O.body := hpq.1.2
  have h : 0 < ‖q-p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have he : dist p q = ‖q-p‖ := by rw [dist_eq_norm, norm_sub_rev]
  change Impact O (p, dir (q-p)) (flightTime O.collision (p, dir (q-p)))
    (O.collision (p, dir (q-p)))
  rw [flightTime, O.collision_chord hp hq hne]
  dsimp only
  rw [he]
  refine ⟨h, ?_, ?_, hq, rfl⟩
  · intro u hu hu'
    let a := u / ‖q-p‖
    have ha : 0 < a := div_pos hu h
    have ha' : a < 1 := (div_lt_one h).mpr hu'
    apply O.strict.openSegment_subset (O.boundary_inside hp) (O.boundary_inside hq) hne.symm
    refine ⟨1-a, a, sub_pos.mpr ha', ha, by ring, ?_⟩
    change (1-a) • p + a • q = p + u • dir (q-p)
    rw [dir, smul_smul, ← div_eq_mul_inv, sub_smul, one_smul, smul_sub]
    unfold a
    abel
  · change p + ‖q-p‖ • dir (q-p) = q
    rw [rescale_dir]
    abel

end Billiards.Entropy.Oval
