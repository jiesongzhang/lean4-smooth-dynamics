module

public import Billiards.RestartFlowInstalled

/-!
# Coded launches visit the specified cap phases

The phase data used for the collision-map argument coincide with the
vertices of the continuous-time trajectories. Late configurations are
reached at arbitrarily large physical times.
-/

@[expose] public section

noncomputable section
namespace Billiards.Flow

open Entropy Optics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {O : Oval E} {p q r : E × E} {s t : ℝ}

theorem At.zero (O : Oval E) (p : E × E) : At O p 0 p := by
  have h : Clear O p 0 := ⟨le_rfl, fun _ hu hv => (hu.not_ge hv).elim⟩
  simpa using At.free h

theorem Impact.at_end (h : Impact O p s q) : At O p s q := by
  simpa using At.hit h (At.zero O q)

theorem At.concat (h : At O p s q) (k : At O q t r) : At O p (s+t) r :=
  (h.continue_iff k.nonneg r).mpr k

theorem impact_between (hp : p.1 ∈ frontier O.body) (hq : q.1 ∈ frontier O.body)
    (hd : 0 < dist p.1 q.1) (hv : p.2 = dir (q.1-p.1))
    (hb : bounce p.2 (O.normal q.1) = q.2) :
    Impact O p (dist p.1 q.1) q := by
  have he : p.1 + dist p.1 q.1 • p.2 = q.1 := by
    rw [hv, dist_comm, dist_eq_norm, rescale_dir]
    abel
  exact ⟨hd, inside_chord (O.boundary_inside hp) (O.boundary_inside hq) (dist_pos.mp hd) he,
    he, hq, hb⟩

end Billiards.Flow

namespace Billiards.Entropy.BeamChain

open Billiards.Flow Billiards.Coding Billiards.Restart Billiards.Optics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {δ : ℝ} {f : Frame E} {O : Oval E} {Q A : Type} {blank : A} {T : Table Q A}
  (S : BeamChain T δ blank f) (H : Installed S.sides O) (R : S.Routing)
include H R

theorem chord_impact (c : Config Q A) (i : ℕ) (hi : i < S.d c + 2) :
    Impact O (S.ray c i) (dist (S.ray c i).1 (S.ray c (i+1)).1) (S.ray c (i+1)) := by
  have m := R.mirrors H
  have low : (1:ℝ)/2 ≤ dist (S.ray c i).1 (S.ray c (i+1)).1 :=
    phase_chord_lower (S.port c).A (S.port c).B (-f.H) (S.length_formula c).2
      S.sides.small ((S.port c).solved S.sides.small (S.d c)) i hi
  exact impact_between (m.side_mem c i (by omega)) (m.side_mem c (i+1) (by omega))
    (by linarith) (S.direction c i hi) (m.reflects c i hi)

theorem ray_entry (c : Config Q A) :
    ∃ t, At O (aim f (S.heightAt c)) t (S.ray c 0) := by
  have hy : S.heightAt c ∈ Set.Ioo (-δ) δ := S.P.fits_height c
  obtain ⟨a, ha, he⟩ := H.left_coord hy
  have hb := (H.left _ hy).1
  have hp := H.interior _ hy
  have hne : f.coord (1/2) (S.heightAt c) ≠ S.sides.L (S.heightAt c) :=
    fun e => hb.2 (e ▸ hp)
  have hpos : (0:ℝ) < 1/2-a := by linarith
  have eq : (advance (aim f (S.heightAt c)) (1/2-a)).1 = S.sides.L (S.heightAt c) := by
    rw [aim, horizontal, sub_sub_cancel, he]
  refine ⟨1/2-a, Impact.at_end ?_⟩
  rw [S.first]
  refine ⟨hpos, inside_chord (interior_subset hp) (O.boundary_inside hb) hne
    (v := -f.H) eq, eq, hb, ?_⟩
  change bounce (-f.H) (O.normal (S.port c).A.pt) = S.u c
  rw [((R.mirrors H).left c).2, S.first_bounce]

theorem reach_ray (c : Config Q A) (i : ℕ) (hi : i ≤ S.d c + 2) :
    ∃ t, At O (aim f (S.heightAt c)) t (S.ray c i) := by
  induction i with
  | zero => exact S.ray_entry H R c
  | succ i ih =>
    obtain ⟨t, ht⟩ := ih (by omega)
    exact ⟨_, ht.concat (S.chord_impact H R c i hi).at_end⟩

theorem jump (c : Config Q A) :
    ∃ t : ℝ, 1 ≤ t ∧ At O (aim f (S.heightAt c)) t (aim f (S.heightAt (T.step c))) := by
  let F := S.returnFamily H H.height_bound R
  obtain ⟨x, hx, hy, hz⟩ := matched_points S.P.alphabet S.P.label S.P.scale S.P.pos blank T c
  refine ⟨F.time (address c), F.lower _, ?_⟩
  unfold heightAt
  rw [hy, hz]
  have h := (F.through (address c) x hx 0 le_rfl _).mpr (At.zero O _)
  rwa [add_zero] at h

theorem reach_launch (c : Config Q A) (n : ℕ) :
    ∃ t : ℝ, n ≤ t ∧ At O (aim f (S.heightAt c)) t (aim f (S.heightAt (T.step^[n] c))) := by
  induction n with
  | zero => exact ⟨0, by norm_num, At.zero _ _⟩
  | succ n ih =>
    obtain ⟨t, ht, a⟩ := ih
    obtain ⟨s, hs, b⟩ := S.jump H R (T.step^[n] c)
    rw [Function.iterate_succ_apply']
    exact ⟨t+s, by push_cast; linarith, a.concat b⟩

end Billiards.Entropy.BeamChain
