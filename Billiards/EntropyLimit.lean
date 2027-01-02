module

public import Billiards.EntropyPeriodicLegs
public import Billiards.RestartFlowOmega

/-! # The vertical omega-limit criterion, §5

For nonperiodic inputs we use the late visits to central flights of the
long optical chains. For periodic inputs we use the *closed* finite union
of flight segments, which includes incoming endpoint velocities.
-/

@[expose] public section

noncomputable section
namespace Billiards.Entropy.BeamChain

open Billiards.Flow Billiards.Coding Billiards.Restart Billiards.Optics Filter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {δ : ℝ} {f : Frame E} {O : Oval E} {Q A : Type} {blank : A} {T : Table Q A}
  (S : BeamChain T δ blank f) (H : Installed S.sides O) (routing : S.Routing)
  (c : Config Q A)
include H routing

theorem periodic_excludes_pole (period : ∃ n : ℕ, 0 < n ∧ T.step^[n] c = c) (j : ℕ) :
    project f (pole f.vertical S.sides.radius j) ∉
      omegaLimit atTop (billiard O f) {Billiards.launch (S.heightAt c)} := by
  obtain ⟨k, hk, he⟩ := (S.periodic_iff H routing c).mpr period
  let x := S.launch c
  have hp : Function.IsPeriodicPt O.collision k x := he
  let P := Set.range (fun n : ℕ => O.collision^[n] x)
  have hf : P.Finite := finite_periodic_range hk hp
  have hsub : P ⊆ O.phases := by
    have sub := (routing.mirrors H).subset_phases
    rw [coded_eq H routing] at sub
    rintro z ⟨n, rfl⟩
    apply sub
    apply subset_closure
    rw [S.visited_eq H routing]
    exact ⟨c, n, rfl⟩
  have inv : Set.MapsTo O.collision P P := by
    rintro z ⟨n, rfl⟩
    exact ⟨n+1, Function.iterate_succ_apply' O.collision n x⟩
  let C := ⋃ p ∈ P, O.closedLeg p
  have compact : IsCompact C := hf.isCompact_biUnion (fun p _ => O.compact_closedLeg p)
  have hproj : Continuous (project f) := by unfold project X Y; fun_prop
  obtain ⟨s, start⟩ := S.ray_entry H routing c
  have tail (t : ℝ) (ht : s ≤ t) :
      billiard O f t (Billiards.launch (S.heightAt c)) ∈ project f '' C := by
    have h := sub_nonneg.mpr ht
    have eq := start.shift h
    rw [show s + (t-s) = t by ring] at eq
    rw [billiard, embed_launch, eq]
    have hx : x ∈ P := ⟨0, rfl⟩
    exact ⟨_, O.motion_in_legs hsub inv hx _ h, rfl⟩
  intro hm
  obtain ⟨q, hq, e⟩ := omega_closed_tail (φ := billiard O f)
    (x := Billiards.launch (S.heightAt c)) (compact.image hproj).isClosed s tail hm
  have eq := congrArg (embed f) e
  rw [H.plane.embed_project, H.plane.embed_project] at eq
  rw [eq] at hq
  obtain ⟨p, hP, leg⟩ := Set.mem_iUnion₂.mp hq
  have same := O.inward_at_start (hsub hP) leg (pole_normal H.circular H.positive j).1
    (pole_inward H.circular H.positive j)
  obtain ⟨n, rfl⟩ := hP
  exact no_periodic_pole H.circular H.positive (S.launch_in c) hk hp n j same.symm

/-- A single pole already distinguishes the two kinds of inputs. The
nonperiodic case contains every phase of the vertical periodic orbit. -/
theorem vertical_omega_iff [Finite Q] [Finite A] :
    project f '' Vertical f.vertical S.sides.radius ⊆
        omegaLimit atTop (billiard O f) {Billiards.launch (S.heightAt c)} ↔
      ¬ ∃ n : ℕ, 0 < n ∧ T.step^[n] c = c := by
  constructor
  · intro sub per
    have hpos : 0 < diameterTime S.sides.radius := by
      unfold diameterTime
      linarith [H.positive]
    have hv : pole f.vertical S.sides.radius 0 ∈ Vertical f.vertical S.sides.radius :=
      ⟨0, by decide, 0, ⟨le_rfl, hpos⟩, (advance_zero _).symm⟩
    exact S.periodic_excludes_pole H routing c per 0 (sub ⟨_, hv, rfl⟩)
  · rintro nonperiodic _ ⟨q, hq, rfl⟩
    apply omega_singleton_tails.mpr
    exact S.vertical_limit H routing c ((T.escape_iff_nonperiodic c).mpr nonperiodic) hq

theorem nonhalting_iff_vertical [Finite Q] [Finite A] {halts : Prop}
    (restart : halts ↔ ∃ n : ℕ, 0 < n ∧ T.step^[n] c = c) :
    ¬ halts ↔ project f '' Vertical f.vertical S.sides.radius ⊆
      omegaLimit atTop (billiard O f) {Billiards.launch (S.heightAt c)} := by
  rw [S.vertical_omega_iff H routing c, restart]

end Billiards.Entropy.BeamChain
