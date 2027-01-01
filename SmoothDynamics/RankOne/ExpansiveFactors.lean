/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.DeformationCount
import Mathlib.Tactic.Choose

/-!
# Counting smooth factors of an expansive marked family

A smooth conjugacy on two covers gives, by projecting on the target
side, a smooth factor from the source cover to the target manifold.
Smoothness descends through this map by local sections. Consequently
only the source cover needs to be counted. Neither lifting the target
marking nor checking expansivity on a cover is necessary.
-/

@[expose] public section

open Function Manifold TopologicalSpace
open scoped ContDiff

namespace SmoothDynamics.RankOne

variable {Y : Type*} [MetricSpace Y]

private theorem between_multiples {g : Y → Y} (hg : UniformContinuous g)
    {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ y z, (∀ k : ℕ, dist (g^[n]^[k] y) (g^[n]^[k] z) < δ) →
      ∀ m : ℕ, dist (g^[m] y) (g^[m] z) < ε := by
  let p : Y → Fin n → Y := fun y i => g^[i.val] y
  have hp : UniformContinuous p :=
    uniformContinuous_pi.mpr fun i => UniformContinuous.iterate g i.val hg
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.mp hp ε hε
  refine ⟨δ, hδ, fun y z hyz m => ?_⟩
  have h := (dist_pi_lt_iff hε).mp (hd (hyz (m / n))) ⟨m % n, Nat.mod_lt _ hn⟩
  simpa only [p, ← iterate_mul, ← iterate_add_apply, Nat.mod_add_div] using h

/-- Any positive power of a uniformly bicontinuous expansive map is expansive. -/
theorem ExpansiveAt.power {g : Equiv.Perm Y} {ε : ℝ} (he : ExpansiveAt g ε)
    (hg : UniformContinuous g) (hi : UniformContinuous g.symm) {n : ℕ} (hn : 0 < n) :
    ∃ δ, ExpansiveAt (g ^ n) δ := by
  obtain ⟨d, hd, hf⟩ := between_multiples hg hn he.1
  obtain ⟨e, he', hb⟩ := between_multiples hi hn he.1
  refine ⟨min d e, lt_min hd he', fun y z hyz hzy => he.2 y z (hf y z ?_) (hb y z ?_)⟩
  · rw [Equiv.Perm.coe_pow] at hyz
    exact fun k => (hyz k).trans_le (min_le_left _ _)
  · rw [← Equiv.Perm.inv_def, ← inv_pow, Equiv.Perm.coe_pow, Equiv.Perm.inv_def] at hzy
    exact fun k => (hzy k).trans_le (min_le_right _ _)

variable {X Z ι : Type*} {E F H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace G]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
    [TopologicalSpace X] [ChartedSpace H X] [ChartedSpace G Y]

/-- A smooth surjective semiconjugacy through which smoothness descends. -/
def SmoothFactor (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F G)
    (f : Equiv.Perm X) (g : Equiv.Perm Y) : Prop :=
  ∃ p : X → Y, Semiconj p f g ∧ Surjective p ∧ ContMDiff I J ∞ p ∧
    ∀ u : Y → Y, ContMDiff I J ∞ (u ∘ p) → ContMDiff J J ∞ u

/-- Project a conjugacy to an arbitrary lift on the target side. The target
projection can be any surjective submersion, including an infinite cover. -/
theorem SmoothFactor.of_conjugacy [TopologicalSpace Z] [ChartedSpace H Z] [I.Boundaryless]
    {f : Equiv.Perm X} {g : Equiv.Perm Y} {b : Equiv.Perm Z}
    {q : Z → Y} (hq : IsSubmersion I J ∞ q) (hs : Surjective q) (hb : Semiconj q b g)
    (P : X ≃ₘ⟮I, I⟯ Z) (hP : Semiconj P f b) : SmoothFactor I J f g := by
  refine ⟨q ∘ P, hb.comp_left hP, hs.comp P.surjective, hq.contMDiff.comp P.contMDiff, ?_⟩
  intro u hu
  apply (smooth_iff_precomp hq hs).mpr
  simpa only [comp_def, Diffeomorph.apply_symm_apply] using hu.comp P.symm.contMDiff

/-- For a fixed source, count the parameters admitting such a smooth
factor. The proof uses expansivity only on the original target. -/
theorem ExpansiveAt.countable_factors [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [SecondCountableTopology Y]
    {g : Equiv.Perm Y} {ε : ℝ} (he : ExpansiveAt g ε)
    (I : ModelWithCorners ℝ E H) (f : Equiv.Perm X) (β : ι → Equiv.Perm Y) (h : ι → Y ≃ₜ Y)
    (hc : ∀ t, Semiconj (h t) g (β t))
    (hs : ∀ t s, ContMDiff J J ∞ (h t ∘ (h s).symm) → t = s) :
    Set.Countable {t | SmoothFactor I J f (β t)} := by
  let T := {t | SmoothFactor I J f (β t)}
  choose P hP using fun t : T => t.property
  let p : T → C(X, Y) := fun t =>
    ⟨(h t).symm ∘ P t, (h t).symm.continuous.comp (hP t).2.2.1.continuous⟩
  have hp (t : T) : Semiconj (p t) f g :=
    ((hc t).inverse_left (h t).symm_apply_apply (h t).apply_symm_apply).comp_left (hP t).1
  refine Set.countable_coe_iff.mp (he.countable_family hp ?_)
  intro t s hts
  apply Subtype.ext
  apply hs
  apply (hP s).2.2.2
  have hcomp : (h t ∘ (h s).symm) ∘ P s = P t := by
    funext x
    have h' := DFunLike.congr_fun hts x
    change (h t).symm (P t x) = (h s).symm (P s x) at h'
    rw [comp_apply, comp_apply, ← h', Homeomorph.apply_symm_apply]
  rw [hcomp]
  exact (hP t).2.2.1

end SmoothDynamics.RankOne
