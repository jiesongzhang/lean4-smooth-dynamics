module

public import Billiards.EntropyPeriodicLegs
public import Billiards.RestartFlowOmega
public import Billiards.Universal
public import Billiards.Joined
public import Billiards.EntropyConclusion

@[expose] public section

noncomputable section

-- FilePart_Limit
/-! # The vertical omega-limit criterion, §5

For nonperiodic inputs we use the late visits to central flights of the
long optical chains. For periodic inputs we use the *closed* finite union
of flight segments, which includes incoming endpoint velocities.
-/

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

-- FilePart_Universal
/-!
# One dyadic reduction for three dynamical observations

On the very same valid inputs, containing the vertical orbit in the
omega-limit set tests *nonhalting*. Even a semidecision procedure agreeing
with this test just on the encoded dyadics would suffice to enumerate the
complement of the halting problem.
-/

namespace Billiards.Entropy

open Billiards.Optics Billiards.Flow Billiards.Restart Billiards.UniversalReduction
open Billiards.Restart.Compiler (Program)
open Filter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {δ : ℝ} {f : Frame E} {O : Oval E} (U : Input)
  (S : BeamChain U.machine.table δ U.machine.blank f) (H : Installed S.sides O)
  (routing : S.Routing)

def VerticalLimit (O : Oval E) (f : Frame E) (ρ : ℝ) (d : ℕ × ℕ) : Prop :=
  project f '' Vertical f.vertical ρ ⊆
    omegaLimit atTop (billiard O f) {Billiards.launch (value d)}

include H routing

theorem vertical_on_input (p : Program) (n : ℕ) :
    ¬ (Nat.Partrec.Code.eval p n).Dom ↔
      VerticalLimit O f S.sides.radius (reduction U S.P n p) := by
  let _ := U.machine.finiteQ
  let _ := U.machine.finiteA
  rw [VerticalLimit, value_reduction]
  exact S.nonhalting_iff_vertical H routing (U.machine.start p n) (U.machine.periodic p n)

theorem three_tests (p : Program) (n : ℕ) :
    let d := reduction U S.P n p
    let halts := (Nat.Partrec.Code.eval p n).Dom
    (halts ↔ Reaches (billiard O f) (detector U S.P) d) ∧
    (halts ↔ Periodic (billiard O f) d) ∧
    (¬ halts ↔ VerticalLimit O f S.sides.radius d) := by
  obtain ⟨h₁,h₂⟩ := same_inputs U S.P (S.beamReturn H H.height_bound routing) n p
  exact ⟨h₁,h₂,vertical_on_input U S H routing p n⟩

theorem vertical_not_re (n : ℕ) (F : (ℕ × ℕ) → Prop)
    (agrees : ∀ p : Program, F (reduction U S.P n p) ↔
      VerticalLimit O f S.sides.radius (reduction U S.P n p)) :
    ¬ REPred F := by
  intro h
  apply ComputablePred.halting_problem_not_re n
  have pred : REPred (fun p => F (reduction U S.P n p)) := by
    unfold REPred at h ⊢
    exact h.comp (reduction_computable U S.P n)
  exact pred.of_eq (fun p => (agrees p).trans (vertical_on_input U S H routing p n).symm)

end Billiards.Entropy

-- FilePart_OneTable
/-!
# The same table for the three tests and both entropy conclusions

The parameters of the reversible machine, section and optical construction
in this theorem are existentially quantified. The set on which the collision
entropy is measured uses the boundary hits of actual physical histories.
-/

namespace Billiards.Entropy

open Billiards.Restart Billiards.Coding Billiards.Flow Billiards.UniversalReduction
open Billiards.Restart.Compiler (Program)

def DiameterCriterion (O : Oval Plane) (ρ : ℝ) (e : Program × ℕ → ℕ × ℕ) : Prop :=
  0 < ρ ∧
  (∀ p ∈ Vertical standardFrame.vertical ρ,
    physical O (2*diameterTime ρ) (project standardFrame p) = project standardFrame p) ∧
  (∀ p n, ¬ (Nat.Partrec.Code.eval p n).Dom ↔ VerticalLimit O standardFrame ρ (e (p,n))) ∧
  (∀ n (F : (ℕ × ℕ) → Prop),
    (∀ p, F (e (p,n)) ↔ VerticalLimit O standardFrame ρ (e (p,n))) → ¬ REPred F)

theorem diameter_test {δ : ℝ} (U : Input)
    (P : Parameters U.machine.A U.machine.Q U.machine.blank δ)
    (D : PhysicalTable P U.machine.table) :
    DiameterCriterion D.O D.chain.sides.radius (fun x => reduction U P x.2 x.1) := by
  refine ⟨D.installed.positive, ?_, ?_, ?_⟩
  · intro p hp
    rw [physical, billiard, standardFrame_full.embed_project,
      vertical_periodic D.installed.circular D.installed.positive hp]
  · intro p n
    have h := vertical_on_input U D.chain D.installed D.routing p n
    rwa [D.data] at h
  · intro n F
    have h := vertical_not_re U D.chain D.installed D.routing n F
    rwa [D.data] at h

theorem same_table_dynamics :
    ∃ (a : ℕ) (U : Input) (P : Parameters U.machine.A U.machine.Q U.machine.blank ((2:ℝ)^a)⁻¹)
      (D : PhysicalTable P U.machine.table),
      let K := closure (D.chain.hits D.O)
      let e := fun x : Program × ℕ => reduction U P x.2 x.1
      Function.Injective (fun x => value (e x)) ∧
      UniversalBilliard D.O ((2:ℝ)^a)⁻¹ (detector U P) e ∧
      DiameterCriterion D.O D.chain.sides.radius e ∧
      CollisionData D.O K ∧ SuspensionData D.O K := by
  obtain ⟨a,U,P,D,γ,_,_,_,hc,hi,hb⟩ := one_table
  let _ := U.machine.finiteQ
  let _ := U.machine.finiteA
  let c : Config U.machine.Q U.machine.A := ⟨fun _ => U.machine.blank,U.machine.source,0⟩
  rw [← D.chain.hits_eq D.installed D.routing] at hc
  exact ⟨a,U,P,D,hi,hb,diameter_test U P D,hc,
    D.chain.suspended_hits D.installed D.routing c⟩

end Billiards.Entropy
