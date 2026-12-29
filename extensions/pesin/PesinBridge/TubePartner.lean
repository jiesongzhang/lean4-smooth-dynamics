module

public import PesinBridge.TubeDistance
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Tactic.Linarith

/-!
# Continuous plaque partners selected by closed backward tubes

At a compact set of centers, a common window of transverse coordinates
can be lifted inside a compact chart by testing all backward iterates.
Uniqueness on a larger tube gives both continuity of the selection and
agreement of the entire parametrizations when they share one point.
-/

@[expose] public section

open Set

namespace InvariantGraphs

variable {X U : Type*} [MetricSpace X] [MetricSpace U] {f : X ≃ X}
    {t R : ℝ} {D A : Set X} {B : Set U} {π : X → U}

/-- A compact family of tubes lifting a common coordinate window admits
a continuous selection on the window. No topology on the space of leaves
or continuity in the choice of leaf coordinates is required. -/
theorem exists_tube_partner (hi : Continuous f.symm) (hD : IsCompact D) (hA : IsCompact A)
    (hAD : A ⊆ D) (hB : IsCompact B) (hπ : ContinuousOn π D) (hR : 0 < R)
    (hgood : ∀ x ∈ A, Set.InjOn π (D ∩ Tube f t (4 * R) x) ∧ π x ∈ interior B ∧
      B ⊆ π '' (D ∩ Tube f t R x)) :
    ∃ q : X × U → X, ContinuousOn q (A ×ˢ B) ∧
      (∀ x ∈ A, ∀ u ∈ B, q (x, u) ∈ D ∩ Tube f t R x ∧ π (q (x, u)) = u) ∧
      (∀ x ∈ A, q (x, π x) = x) ∧
      ∀ x ∈ A, ∀ y ∈ A, ∀ s ∈ B, q (x, s) = q (y, s) → ∀ u ∈ B, q (x, u) = q (y, u) := by
  classical
  have hex (p : X × U) : ∃ z, p ∈ A ×ˢ B → z ∈ D ∩ Tube f t R p.1 ∧ π z = p.2 := by
    by_cases hp : p ∈ A ×ˢ B
    · obtain ⟨z, hz⟩ := (hgood p.1 hp.1).2.2 hp.2
      exact ⟨z, fun _ => hz⟩
    · exact ⟨p.1, fun h => (hp h).elim⟩
  choose q hq using hex
  have hwide : R ≤ 4 * R := by linarith
  have hu {p : X × U} (hp : p ∈ A ×ˢ B) {z : X} (hz : z ∈ D ∩ Tube f t (4 * R) p.1)
      (heq : π z = p.2) : q p = z := by
    obtain ⟨⟨hd, ht⟩, he⟩ := hq p hp
    exact (hgood _ hp.1).1 ⟨hd, tube_mono hwide ht⟩ hz (he.trans heq.symm)
  refine ⟨q, ?_, fun x hx u hu' => hq (x, u) ⟨hx, hu'⟩, ?_, ?_⟩
  · let K := (A ×ˢ B) ×ˢ D
    have hc : IsCompact K := (hA.prod hB).prod hD
    have hπ' : ContinuousOn (fun p : (X × U) × X => π p.2) K :=
      hπ.comp continuous_snd.continuousOn (fun _ hp => hp.2)
    let L := {p ∈ K | π p.2 = p.1.2}
    have hl : IsCompact L := hc.of_isClosed_subset
      (hc.isClosed.isClosed_eq hπ' continuous_fst.snd.continuousOn) (fun _ h => h.1)
    have ht : IsClosed {p : (X × U) × X | p.2 ∈ Tube f t R p.1.1} :=
      (isClosed_tube hi t R).preimage (continuous_fst.fst.prodMk continuous_snd)
    apply continuousOn_iff_isClosed.mpr
    intro F hF
    refine ⟨_, (((hl.inter_right ht).inter_right (hF.preimage continuous_snd)).image
      continuous_fst).isClosed, ?_⟩
    ext p
    constructor
    · rintro ⟨hz, hp⟩
      obtain ⟨⟨hd, ht'⟩, he⟩ := hq p hp
      exact ⟨⟨(p, q p), ⟨⟨⟨⟨hp, hd⟩, he⟩, ht'⟩, hz⟩, rfl⟩, hp⟩
    · rintro ⟨⟨⟨p', z⟩, ⟨⟨⟨⟨-, hd⟩, he⟩, ht'⟩, hz⟩, rfl⟩, hp⟩
      exact ⟨show q p' ∈ F from (hu hp ⟨hd, tube_mono hwide ht'⟩ he).symm ▸ hz, hp⟩
  · intro x hx
    refine hu ⟨hx, interior_subset (hgood _ hx).2.1⟩ ⟨hAD hx, ?_⟩ rfl
    intro n
    rw [dist_self]
    exact mul_nonneg (hR.le.trans hwide) (Real.exp_pos _).le
  · intro x hx y hy s hs he u hu'
    have hxs := (hq (x, s) ⟨hx, hs⟩).1.2
    rw [he] at hxs
    have hxy := tube_add hxs (tube_symm (hq (y, s) ⟨hy, hs⟩).1.2)
    obtain ⟨⟨hd, ht⟩, heq⟩ := hq (y, u) ⟨hy, hu'⟩
    exact hu ⟨hx, hu'⟩ ⟨hd, tube_mono (by linarith : R + R + R ≤ 4 * R) (tube_add hxy ht)⟩ heq

end InvariantGraphs
