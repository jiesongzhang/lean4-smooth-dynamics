module

public import Billiards.EntropyImpact
public import Billiards.EntropySuspended

/-!
# Projection of the suspension to billiard trajectories

The ambient phase coordinates have a jump in velocity at a collision.
The half-open representative uses the outgoing velocity at that instant.
We verify agreement with the unit-speed motion relation, including the
case in which the observation time falls exactly on a collision.
-/

@[expose] public section

noncomputable section
namespace Billiards.Entropy

open Billiards.Flow Billiards.Restart Billiards.Optics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {O : Oval E} {K : Set (E × E)}

namespace FlightBase

variable (R : FlightBase O.collision K)

def observe (z : R.band) : E × E :=
  let h := R.every_phase z
  advance h.choose.val h.choose_spec.choose

theorem observe_at (x : K) {t : ℝ} (ht : t ∈ Set.Ico 0 (R.roof x.val)) :
    R.observe (R.flow t (R.basePoint x)) = advance x.val t := by
  let h := R.every_phase (R.flow t (R.basePoint x))
  have hu := h.choose_spec.choose_spec.1
  have eq := congrArg Subtype.val h.choose_spec.choose_spec.2
  rw [R.flow_base, R.flow_base, R.chart_wrap h.choose.property ⟨hu.1, hu.2.le⟩,
    R.chart_wrap x.property ⟨ht.1, ht.2.le⟩] at eq
  obtain ⟨ex, et⟩ := R.wrap_injective h.choose.property x.property hu ht eq
  change advance h.choose.val h.choose_spec.choose = _
  exact congrArg₂ advance ex et

@[simp] theorem observe_base (x : K) : R.observe (R.basePoint x) = x.val := by
  have h := R.observe_at x (t := 0) ⟨le_rfl, R.positive x.property⟩
  simpa only [Flow.map_zero, id_eq, advance_zero] using h

def Physical : Prop := ∀ x ∈ K, Impact O x (R.roof x) (O.collision x)

theorem follows_base (h : R.Physical) (x : K) (t : ℝ) (ht : 0 ≤ t) :
    At O x.val t (R.observe (R.flow t (R.basePoint x))) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2*t)
  induction n generalizing x t with
  | zero => push_cast at hn; linarith
  | succ n ih =>
    have leg := h x.val x.property
    by_cases short : t < R.roof x.val
    · rw [R.observe_at x ⟨ht, short⟩]
      exact At.free (leg.clear ht short)
    let y : K := ⟨O.collision x.val, R.invariant x.property⟩
    have t' : 0 ≤ t - R.roof x.val := by linarith
    have tail := ih y (t - R.roof x.val) t'
      (by push_cast at hn; linarith [R.lo _ x.property])
    have whole := At.hit leg tail
    have shift : R.flow t (R.basePoint x) = R.flow (t - R.roof x.val) (R.basePoint y) := by
      change R.flow t (R.basePoint x) =
        R.flow (t - R.roof x.val) (R.basePoint ⟨O.collision x.val, R.invariant x.property⟩)
      rw [← (R.first_return x).1, ← R.flow.map_add, sub_add_cancel]
    rw [shift]
    rwa [show R.roof x.val + (t - R.roof x.val) = t by ring] at whole

theorem follows (h : R.Physical) (z : R.band) (t : ℝ) (ht : 0 ≤ t) :
    At O (R.observe z) t (R.observe (R.flow t z)) := by
  obtain ⟨x, u, hu, rfl⟩ := R.every_phase z
  have whole := R.follows_base h x (u+t) (add_nonneg hu.1 ht)
  have result := ((h _ x.property).clear hu.1 hu.2).after ht whole
  rw [R.observe_at x hu, ← R.flow.map_add, add_comm t u]
  exact result

end FlightBase

namespace BeamChain

variable [ProperSpace E] {Q A : Type} {T : Table Q A} {δ : ℝ} {blank : A} {f : Frame E}
  (S : BeamChain T δ blank f)

theorem physical (H : Installed S.sides O) (routing : S.Routing) :
    (S.suspended H routing).Physical := by
  have sub := (routing.mirrors H).subset_phases
  rw [coded_eq H routing] at sub
  exact fun _ hz => O.impact (sub hz)

theorem projected_motion (H : Installed S.sides O) (routing : S.Routing)
    (z : (S.suspended H routing).band) (t : ℝ) (ht : 0 ≤ t) :
    let R := S.suspended H routing
    motion O t (R.observe z) = R.observe (R.flow t z) :=
  ((S.suspended H routing).follows (S.physical H routing) z t ht).value

end BeamChain
end Billiards.Entropy
