module

public import Billiards.Entropy
public import Billiards.EntropyImpact
public import Billiards.RestartFlowVisits

/-!
# Collision phases reached from the interior section

The union of the finite blocks is exactly the set of outgoing boundary
phases seen at nonnegative physical times on all the encoded trajectories.
Thus the set in the entropy estimate can be defined solely in terms of
the billiard motion and the launch heights.
-/

@[expose] public section

noncomputable section
namespace Billiards.Entropy

open Billiards.Flow Billiards.Restart Billiards.Optics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {O : Oval E}

theorem Oval.boundary_history {K : Set (E × E)} (sub : K ⊆ O.phases)
    (inv : Set.MapsTo O.collision K K) {p z : E × E} {t : ℝ}
    (hist : At O p t z) (start : p ∈ K) (edge : z.1 ∈ frontier O.body) : z ∈ K := by
  induction hist with
  | @free p t a =>
    rcases a.nonneg.eq_or_lt with zero | pos
    · rwa [← zero, advance_zero]
    exact (edge.2 (a.inside t pos le_rfl)).elim
  | @hit p q r u v a b ih =>
    have he := (a.unique (O.impact (sub start))).2
    exact ih (by rw [he]; exact inv start) edge

namespace BeamChain

variable [CompleteSpace E] {δ : ℝ} {f : Frame E} {Q A : Type} {blank : A} {T : Table Q A}
  (S : BeamChain T δ blank f) (H : Installed S.sides O) (routing : S.Routing)

/-- Every collision along a physical forward trajectory from a coded launch. -/
def hits (O : Oval E) : Set (E × E) :=
  {z | z.1 ∈ frontier O.body ∧ ∃ (c : Config Q A) (t : ℝ), 0 ≤ t ∧
    z = motion O t (aim f (S.heightAt c))}

include H routing

theorem initial_impact (c : Config Q A) :
    ∃ s, Impact O (aim f (S.heightAt c)) s (S.ray c 0) := by
  have hy : S.heightAt c ∈ Set.Ioo (-δ) δ := S.P.fits_height c
  have hz : S.heightAt (T.step c) ∈ Set.Ioo (-δ) δ := S.P.fits_height _
  let P := positions S.sides (S.d c) (S.heightAt c) (S.heightAt (T.step c)) hy hz
  have hp := H.polygon (S.length_formula c).2 hy hz (routing.point c)
  have he : vertex f P (S.d c + 2) 0 = S.ray c 0 :=
    Prod.ext rfl (positions_direction S.sides (S.d c) _ _ hy hz (S.length_formula c).2 0
      (by omega))
  rw [← he]
  exact ⟨_, hp.entry (H.interior _ hy)⟩

theorem hits_eq : S.hits O = S.visited := by
  have m := routing.mirrors H
  have sub := m.subset_phases
  have inv := (S.data m.traces).invariant
  rw [coded_eq H routing] at sub inv
  ext z
  constructor
  · rintro ⟨edge,c,t,ht,rfl⟩
    have a := S.coded_motion H H.height_bound routing c t ht
    obtain ⟨s,b⟩ := S.initial_impact H routing c
    rcases lt_or_ge t s with early | late
    · rw [(b.clear ht early).value] at edge
      rcases ht.eq_or_lt with zero | pos
      · rw [← zero, advance_zero] at edge
        exact (edge.2 (H.interior _ (S.P.fits_height c))).elim
      exact (edge.2 (b.inside t pos early)).elim
    have eq : t = s + (t-s) := by ring
    have hist' : At O (aim f (S.heightAt c)) (s+(t-s))
        (motion O t (aim f (S.heightAt c))) := by
      rw [← eq]
      exact a
    have hist := b.after (sub_nonneg.mpr late) hist'
    exact Oval.boundary_history (subset_closure.trans sub) inv hist
      ⟨c, 0, (weight_pos _).trans_le (S.length_bound c).1, rfl⟩ edge
  · rintro ⟨c,i,hi,rfl⟩
    rw [(S.length_formula c).1] at hi
    obtain ⟨t, hist⟩ := S.reach_ray H routing c i (by omega)
    exact ⟨m.side_mem c i hi, c, t, hist.nonneg, hist.value.symm⟩

omit [CompleteSpace E] in
theorem physical_entropy [ProperSpace E] [Fintype Q] [Fintype A] (c : Config Q A) :
    let K := closure (S.hits O)
    IsCompact K ∧ O.collision '' K = K ∧
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n →
      Real.log (sepNumber O.collision K ε n : ℝ) ≤ C * (n : ℝ) ^ (1 / 3 : ℝ)) ∧
    Dynamics.coverEntropy O.collision K = 0 := by
  rw [S.hits_eq H routing]
  exact S.oval_entropy H routing c

end BeamChain
end Billiards.Entropy
