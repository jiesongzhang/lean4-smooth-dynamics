module

public import Billiards.EntropyMatching

/-!
# Discrete first returns and the exact set whose entropy is measured

The left side of the oval is separated from every cap and every right
side endpoint by a fixed vertical line. A first return to that side counts
one machine step. Taking all finite collision iterates of all launches
gives exactly the same set as taking the union of all blocks.
-/

@[expose] public section

noncomputable section
namespace Billiards.Entropy

open Billiards.Coding Billiards.Optics Billiards.Restart
open scoped InnerProductSpace

variable {Q A : Type} {T : Table Q A}

namespace ReturnData

variable {X : Type*} {F : X → X} (D : ReturnData T F)

theorem orbit_set : D.coded =
    {z | ∃ (c : Config Q A) (n : ℕ), z = F^[n] (D.entry c)} := by
  ext z
  constructor
  · rintro ⟨c, i, _, eq⟩
    exact ⟨c, i, eq⟩
  · rintro ⟨c, i, rfl⟩
    exact D.invariant.iterate i (D.entry_mem c)

theorem iterate_step (c : Config Q A) (k : ℕ) :
    ∃ n : ℕ, k ≤ n ∧ F^[n] (D.entry c) = D.entry (T.step^[k] c) := by
  induction k generalizing c with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ k ih =>
    obtain ⟨n, hn, h⟩ := ih (T.step c)
    have hd := D.positive c
    refine ⟨n + D.duration c, by omega, ?_⟩
    rw [Function.iterate_add_apply, D.next, Function.iterate_succ_apply]
    exact h

theorem hit_step {J : Set X} (start : ∀ c, D.entry c ∈ J)
    (exclude : ∀ c i, 0 < i → i < D.duration c → F^[i] (D.entry c) ∉ J)
    (inject : Function.Injective D.entry) (c d : Config Q A) (n : ℕ)
    (hit : F^[n] (D.entry c) = D.entry d) :
    ∃ k : ℕ, (0 < n → 0 < k) ∧ T.step^[k] c = d := by
  induction n using Nat.strong_induction_on generalizing c with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with h | h
    · subst n
      exact ⟨0, fun h => h, inject hit⟩
    rcases lt_or_ge n (D.duration c) with short | long
    · exact (exclude c n h short (by rw [hit]; exact start d)).elim
    have hpos := D.positive c
    have next : F^[n - D.duration c] (D.entry (T.step c)) = D.entry d := by
      rw [← D.next, ← Function.iterate_add_apply, Nat.sub_add_cancel long, hit]
    obtain ⟨k, _, he⟩ := ih (n - D.duration c) (by omega) (T.step c) next
    exact ⟨k+1, fun _ => Nat.succ_pos _, by rw [Function.iterate_succ_apply, he]⟩

end ReturnData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {δ : ℝ} {blank : A} {f : Frame E}

/-- All collision phases lying to the left of the fixed vertical line. -/
def leftSection (f : Frame E) : Set (E × E) := {z | ⟪z.1,f.H⟫_ℝ < -1/2}

namespace BeamChain

variable [CompleteSpace E] (S : BeamChain T δ blank f) {O : Oval E}

def launch (c : Config Q A) := S.ray c 0

theorem launch_in (c : Config Q A) : S.launch c ∈ leftSection f := by
  have h := (le_abs_self _).trans (abs_real_inner_le_norm ((S.port c).A.pt - -f.H) f.H)
  rw [inner_sub_left, inner_neg_left, real_inner_self_eq_norm_sq, f.h_unit] at h
  rw [launch, S.first]
  change ⟪(S.port c).A.pt,f.H⟫_ℝ < -1/2
  linarith [(S.port c).nearA]

theorem launch_height (H : Installed S.sides O) (c : Config Q A) :
    ⟪(S.launch c).1,f.V⟫_ℝ = S.heightAt c := by
  rw [launch, S.first]
  exact (H.left _ (S.P.fits_height c)).2

theorem launch_injective (H : Installed S.sides O) : Function.Injective S.launch := by
  intro c c' he
  apply height_injective S.P.alphabet S.P.label S.P.scale S.P.pos
  change S.heightAt c = S.heightAt c'
  rw [← S.launch_height H c, ← S.launch_height H c', he]

theorem excluded (c : Config Q A) (i : ℕ) (hi : 0 < i) (hj : i < S.length c) :
    S.ray c i ∉ leftSection f := by
  rw [(S.length_formula c).1] at hj
  by_cases h : i = S.d c + 2
  · have hr := (neg_le_abs _).trans (abs_real_inner_le_norm ((S.port c).B.pt - f.H) f.H)
    rw [inner_sub_left, real_inner_self_eq_norm_sq, f.h_unit] at hr
    rw [h, S.last]
    change ¬ ⟪(S.port c).B.pt, f.H⟫_ℝ < -1/2
    linarith [(S.port c).nearB]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  have hv : ⟪(f.vertical.alt j).vec, f.H⟫_ℝ = 0 := by
    rw [Axis.alt]
    split
    · exact (real_inner_comm _ _).trans f.orth
    · rw [Axis.opp_vec, inner_neg_left]
      change -⟪f.V,f.H⟫_ℝ = 0
      rw [real_inner_comm, f.orth, neg_zero]
  have hu : ‖S.normal c j‖ = 1 := ((S.port c).solved S.sides.small (S.d c)).unit S.sides.small j
  have hh := (neg_le_abs _).trans (abs_real_inner_le_norm (S.sides.radius • S.normal c j) f.H)
  rw [norm_smul, Real.norm_eq_abs, hu, f.h_unit] at hh
  change ¬ ⟪(S.ray c (j+1)).1,f.H⟫_ℝ < -1/2
  rw [S.cap_position c j (by omega), cap, Axis.impact, inner_add_left, hv]
  linarith [S.sides.small]

theorem visited_eq (H : Installed S.sides O) (routing : S.Routing) :
    S.visited = {z | ∃ (c : Config Q A) (n : ℕ), z = O.collision^[n] (S.launch c)} := by
  rw [← coded_eq H routing]
  exact (S.data (routing.mirrors H).traces).orbit_set

theorem first_return (H : Installed S.sides O) (routing : S.Routing) (c : Config Q A) :
    O.collision^[S.length c] (S.launch c) = S.launch (T.step c) ∧
    ∀ i : ℕ, 0 < i → i < S.length c → O.collision^[i] (S.launch c) ∉ leftSection f := by
  have ht := (routing.mirrors H).traces
  refine ⟨S.next c ht, ?_⟩
  intro i hi hj
  rw [launch, S.follows c ht i hj]
  exact S.excluded c i hi hj

theorem periodic_iff (H : Installed S.sides O) (routing : S.Routing) (c : Config Q A) :
    (∃ n : ℕ, 0 < n ∧ O.collision^[n] (S.launch c) = S.launch c) ↔
    (∃ k : ℕ, 0 < k ∧ T.step^[k] c = c) := by
  let D := S.data (routing.mirrors H).traces
  constructor
  · rintro ⟨n, hn, hit⟩
    obtain ⟨k, hk, eq⟩ := D.hit_step (J := leftSection f) S.launch_in
      (fun d => (S.first_return H routing d).2) (S.launch_injective H) c c n hit
    exact ⟨k, hk hn, eq⟩
  · rintro ⟨k, hk, he⟩
    obtain ⟨n, hn, eq⟩ := D.iterate_step c k
    rw [he] at eq
    exact ⟨n, hk.trans_le hn, eq⟩

end BeamChain
end Billiards.Entropy
