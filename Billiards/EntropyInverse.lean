module

public import Billiards.EntropyChord
public import Billiards.OpticsPath

/-!
# Reversibility of the collision dynamics

Reflecting the outgoing velocity a second time recovers the incoming
one. Strict convexity then determines the previous point uniquely.
Compactness of the invariant set gives continuity of this inverse.
-/

@[expose] public section

noncomputable section
namespace Billiards.Entropy

open Billiards.Optics
open scoped InnerProductSpace Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem bounce_twice (v : E) {n : E} (hn : ‖n‖ = 1) :
    bounce (bounce v n) n = v := by
  rw [bounce, bounce, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn,
    show 2 * (⟪v,n⟫_ℝ - 2 * ⟪v,n⟫_ℝ * (1:ℝ)^2) = -(2 * ⟪v,n⟫_ℝ) by ring, neg_smul]
  abel

theorem Oval.injective (O : Oval E) : Set.InjOn O.collision O.phases := by
  rintro _ ⟨⟨p,q⟩, hpq, rfl⟩ _ ⟨⟨r,s⟩, hrs, rfl⟩ eq
  have hp := O.chord_ne hpq
  have hr := O.chord_ne hrs
  change O.collision (p, dir (q-p)) = O.collision (r, dir (s-r)) at eq
  rw [O.collision_chord hpq.1.1 hpq.1.2 hp, O.collision_chord hrs.1.1 hrs.1.2 hr,
    Prod.mk.injEq] at eq
  obtain ⟨e, h⟩ := eq
  dsimp only at e h hp hr
  subst s
  have hd : bounce (bounce (dir (q-p)) (O.normal q)) (O.normal q) =
      bounce (bounce (dir (q-r)) (O.normal q)) (O.normal q) :=
    congrArg (fun v => bounce v (O.normal q)) h
  have hunit : ‖O.normal q‖ = 1 := O.unit _ hpq.1.2
  rw [bounce_twice _ hunit, bounce_twice _ hunit] at hd
  have hrev : dir (p-q) = dir (r-q) := by rw [dir_flip p q, dir_flip r q, hd]
  have he : p = r := O.unique_hit hpq.1.2 hpq.1.1 hrs.1.1 hp.symm hr.symm hrev
  rw [he]

/-- A map with a continuous inverse on a specified compact domain. -/
structure InverseOn {X : Type*} [TopologicalSpace X] (F : X → X) (K : Set X) where
  inverse : X → X
  maps : Set.MapsTo inverse K K
  continuous : ContinuousOn inverse K
  left : ∀ x ∈ K, inverse (F x) = x
  right : ∀ x ∈ K, F (inverse x) = x

def inverseOfCompact {X : Type*} [TopologicalSpace X] [T2Space X]
    {F : X → X} {K : Set X} (hc : IsCompact K) (hf : ContinuousOn F K)
    (image : F '' K = K) (inject : Set.InjOn F K) : InverseOn F K := by
  let g (y : X) := if h : ∃ x ∈ K, F x = y then h.choose else y
  have spec (y : X) (hy : y ∈ K) : g y ∈ K ∧ F (g y) = y := by
    have h : ∃ x ∈ K, F x = y := image.ge hy
    unfold g
    split
    · rename_i h'
      exact h'.choose_spec
    · contradiction
  have left (x : X) (hx : x ∈ K) : g (F x) = x := by
    obtain ⟨h, e⟩ := spec (F x) (image.le ⟨x, hx, rfl⟩)
    exact inject h hx e
  have cont : ContinuousOn (g ∘ F) K := continuousOn_id.congr (fun _ hx => left _ hx)
  exact ⟨g, fun y hy => (spec y hy).1, by rw [← image]; exact continuousOn_compact_image hc hf cont,
    left, fun y hy => (spec y hy).2⟩

end Billiards.Entropy
