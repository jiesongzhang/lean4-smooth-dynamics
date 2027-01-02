module

public import Billiards.RestartAnalyticSection

/-!
# From physical first returns to crossings in a parallel family

The first return is to the spatial section, with no restriction on the
direction of an earlier crossing. The endpoint direction is then tested
against the prescribed set. We extract the flight index by induction on
the actual trajectory, using uniqueness of successive impacts.
-/

@[expose] public section

noncomputable section
namespace Billiards.AnalyticObstruction

open Entropy Billiards.Flow
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def First (O : Oval E) (S : Section E) (p : E × E) (t : ℝ) (q : E × E) : Prop :=
  At O p t q ∧ 0 < t ∧ S.onLine q.1 ∧
    ∀ s : ℝ, 0 < s → s < t → ∀ r, At O p s r → ¬ S.onLine r.1

def launches (O : Oval E) (S : Section E) (V : Set E) : Set (E × E) :=
  {p | S.onLine p.1 ∧ p.2 ∈ V ∧ ∃ t q, First O S p t q ∧ q.2 ∈ V}

namespace Rays

variable {O : Oval E} {v : E} {B : Rays O v} {S : Section E} {V : Set E}
  {x : ℝ}

theorem positive_first (hx : x ∈ B.J) (hp : B.p 0 x ∈ interior O.body) :
    0 < B.d 0 x := by
  have h := O.strict_support (B.wall 0 x hx) hp
  rw [show B.p 0 x - B.p (0+1) x = -(B.d 0 x • B.u 0 x) by
        rw [B.step _ _ hx]; abel, inner_neg_left, real_inner_smul_left] at h
  by_contra! hd
  linarith [mul_nonpos_of_nonpos_of_nonneg hd (B.incoming 0 x hx).le]

theorem next_hit (hx : x ∈ B.J) (hp : B.p 0 x ∈ interior O.body) (n : ℕ) :
    Impact O (B.p n x,B.u n x) (B.d n x) (B.p (n+1) x,B.u (n+1) x) := by
  cases n with
  | zero => exact B.impact _ x hx (interior_subset hp) (positive_first hx hp)
  | succ n => exact B.impact _ x hx (O.boundary_inside (B.wall _ x hx)) (B.forward _ x hx)

theorem flight_of_history (hx : x ∈ B.J) (hp : B.p 0 x ∈ interior O.body)
    {p q : E × E} {t : ℝ} (traj : At O p t q) (ht : 0 < t)
    (hs : S.onLine q.1) (hi : q.1 ∈ interior O.body)
    (before : ∀ s : ℝ, 0 < s → s < t → ∀ r, At O p s r → ¬ S.onLine r.1)
    (n : ℕ) (e : p = (B.p n x, B.u n x)) :
    ∃ m : ℕ, n ≤ m ∧ B.Cross S m x ∧ B.u m x = q.2 ∧
      ∀ i, n ≤ i → i < m → ¬ B.Cross S i x := by
  induction traj generalizing n with
  | @free p t a =>
    subst p
    exact ⟨n, le_rfl, ⟨t, ht, a.before (next_hit hx hp n), hs⟩, rfl,
      fun _ h₁ h₂ => (h₂.not_ge h₁).elim⟩
  | @hit p r q s t a b ih =>
    subst p
    obtain ⟨es, er⟩ := a.unique (next_hit hx hp n)
    have ht' : 0 < t := by
      rcases b.nonneg.eq_or_lt with h | h
      · have e : q = r := by rw [← b.value, ← h, motion_zero]
        exact (a.boundary.2 (by rw [← e]; exact hi)).elim
      · exact h
    have pre : ∀ u : ℝ, 0 < u → u < t → ∀ z, At O r u z → ¬ S.onLine z.1 :=
      fun u hu hut z hz => before (s+u) (add_pos a.pos hu) (by linarith) z (.hit a hz)
    obtain ⟨m, hm, hit, vel, no⟩ := ih ht' hs hi pre (n+1) er
    refine ⟨m, by omega, hit, vel, fun i hni him hcross => ?_⟩
    rcases hni.eq_or_lt with h | h
    · subst i
      obtain ⟨u, hu, hud, hon⟩ := hcross
      have hus : u < s := hud.trans_eq es.symm
      exact before u hu (by linarith) _ (.free (a.clear hu.le hus)) hon
    · exact no i h him hcross

theorem accepted_of_launch (hx : x ∈ B.J) (inside : ∀ q, S.onLine q → q ∈ interior O.body)
    (hv : S.transverse v) (launch : (B.p 0 x, v) ∈ launches O S V) :
    B.Accepted S V x := by
  obtain ⟨onLine, _, t, q, ⟨traj, ht, hs, pre⟩, hq⟩ := launch
  have hp := inside (B.p 0 x) onLine
  obtain ⟨m, _, hit, vel, no⟩ := flight_of_history hx hp traj ht hs (inside q.1 hs)
    pre 0 (Prod.ext rfl (B.initial x hx).symm)
  have hm : 0 < m := Nat.pos_of_ne_zero fun h => first_leg hx onLine hv (h ▸ hit)
  exact ⟨hx, onLine, hp, m, hm, hit, vel.symm ▸ hq, fun i _ => no i (Nat.zero_le _)⟩

end Rays
end Billiards.AnalyticObstruction
