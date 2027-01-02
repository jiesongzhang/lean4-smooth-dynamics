module

public import Billiards.RestartAnalyticContact
public import Billiards.RestartAnalyticBoundary
public import Billiards.RestartAnalyticPhysical
public import Billiards.RestartAnalyticTapes

/-!
# Analytic obstruction to finite-direction computation

The first positive return of the actual unit-speed billiard trajectory
to a planar section is taken before testing its output direction. Among
a finite set of transverse unit vectors, initial phases whose return
velocity is again in this set form a discrete subspace. In particular,
even on finite tapes there can be no injective coding continuous at the
blank tape with such a return for every code.
-/

@[expose] public section

noncomputable section
namespace Billiards.AnalyticObstruction

open Entropy Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {O : Oval E} {V : Set E} (L : Segment O)

namespace Segment

def coords (p : E × E) : ℝ × E := (L.coord p.1,p.2)

theorem continuous_coords : Continuous L.coords :=
  (L.continuous_coord.comp continuous_fst).prodMk continuous_snd

theorem coords_injOn : Set.InjOn L.coords (launches O L.S V) := by
  intro p hp q hq he
  have h : L.coord p.1 = L.coord q.1 := congrArg Prod.fst he
  have hvel := congrArg Prod.snd he
  refine Prod.ext ?_ hvel
  exact (L.point_coord _ hp.1).symm.trans
    ((congrArg (fun x => L.a + x • L.b) h).trans (L.point_coord _ hq.1))

variable (reg : Regular O) (unit : ∀ v ∈ V, ‖v‖ = 1)
  (trans : ∀ v ∈ V, L.S.transverse v)

def bundle (v : V) : Rays O v.val := family reg (unit _ v.property) L.a L.b

theorem bundle_analytic (v : V) : (L.bundle reg unit v).Analytic :=
  (L.bundle reg unit v).analytic reg

def bundle_grazing (trans : ∀ v ∈ V, L.S.transverse v) (v : V) :
    (L.bundle reg unit v).Grazing :=
  L.grazing reg (unit _ v.property) (trans _ v.property)

include trans in
theorem coords_maps : Set.MapsTo L.coords (launches O L.S V)
    (returning (L.bundle reg unit) L.S) := by
  intro p hp
  let v : V := ⟨p.2,hp.2.1⟩
  have e : (L.bundle reg unit v).p 0 (L.coord p.1) = p.1 := L.point_coord _ hp.1
  have h : L.coord p.1 ∈ (L.bundle reg unit v).J := by
    change Secant O (L.a + L.coord p.1 • L.b) v.val
    exact ⟨0, by rw [zero_smul, add_zero, L.point_coord _ hp.1]; exact L.inside _ hp.1⟩
  refine ⟨v, rfl, Rays.accepted_of_launch h L.inside (trans _ v.property) ?_⟩
  change ((L.bundle reg unit v).p 0 (L.coord p.1), p.2) ∈ launches O L.S V
  rw [e]
  exact hp

end Segment

variable (reg : Regular O) (hV : V.Finite) (unit : ∀ v ∈ V, ‖v‖ = 1)
  (trans : ∀ v ∈ V, L.S.transverse v)

include reg hV unit trans

theorem isolated_return {p : E × E} (hp : p ∈ launches O L.S V) :
    ∀ᶠ q in 𝓝 p, q ∈ launches O L.S V → q = p := by
  have maps := L.coords_maps reg unit trans
  have ev := isolated_phases (L.bundle reg unit) (L.bundle_analytic reg unit)
    (L.bundle_grazing reg unit trans) hV trans (maps hp)
  filter_upwards [L.continuous_coords.continuousAt.eventually ev] with q hq
  exact fun h => L.coords_injOn h hp (hq (maps h))

/-- Discreteness in physical phase space, with its relative topology. -/
theorem analytic_obstruction : IsDiscrete (launches O L.S V) := by
  refine isDiscrete_iff_forall_mem_exists_isOpen.mpr fun p hp => ?_
  have h := isolated_return L reg hV unit trans hp
  obtain ⟨U, sub, ho, hU⟩ := mem_nhds_iff.mp h
  refine ⟨U, ho, Set.ext fun q => ?_⟩
  exact ⟨fun a => sub a.1 a.2, fun a => by
    rw [Set.mem_singleton_iff.mp a]
    exact ⟨hU,hp⟩⟩

variable {A : Type} [TopologicalSpace A]

theorem no_continuous_encoding {a b : A} (hne : b ≠ a)
    (encode : (ℤ → A) → E × E)
    (hc : ContinuousWithinAt encode (finiteTapes a) (fun _ => a))
    (maps : Set.MapsTo encode (finiteTapes a) (launches O L.S V)) :
    ¬ Set.InjOn encode (finiteTapes a) := by
  intro hinj
  exact no_finite_tape_encoding (L.bundle reg unit) (L.bundle_analytic reg unit)
    (L.bundle_grazing reg unit trans) hV trans hne (L.coords ∘ encode)
    (L.continuous_coords.continuousAt.comp_continuousWithinAt hc)
    ((L.coords_maps reg unit trans).comp maps) (L.coords_injOn.comp hinj maps)

end Billiards.AnalyticObstruction
