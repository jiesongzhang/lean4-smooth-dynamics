module

public import Billiards.EntropyHeight
public import Billiards.EntropyPhase

/-! # The collision set obtained from the two circular caps

This file derives the two geometric inputs of the entropy argument from the
fixed-point estimates on the normal vectors. The billiard map only needs
to be continuous on the compact closure of used collisions.
-/

@[expose] public section

namespace Billiards.Entropy

open Billiards.Optics Billiards.Restart

variable {Q A : Type} {T : Table Q A}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {F : E × E → E × E}

/-- Matching of a sequence of complete returns with the optical construction.
The first and last entries are side impacts. There are d+1 cap impacts. -/
structure CapRealization (D : ReturnData T F) where
  axis : Axis E
  radius : ℝ
  small : |radius| ≤ 1/1024
  exitVelocity : E
  speed : ‖exitVelocity‖ ≤ 1
  left : Config Q A → Endpoint axis
  right : Config Q A → Endpoint axis.opp
  left_bound : ∀ c, ‖(left c).pt‖ ≤ 2
  right_bound : ∀ c, ‖(right c).pt‖ ≤ 2
  d : Config Q A → ℕ
  length : ∀ c, D.duration c = d c + 3
  normal : Config Q A → ℤ → E
  fixed : ∀ c, Solves ((left c).segment (right c) (d c)) radius (normal c)
  observe : ∀ c i, i < D.duration c →
    F^[i] (D.entry c) =
      phase (left c) (right c) radius (d c) (normal c) exitVelocity i

namespace CapRealization

variable {D : ReturnData T F} (G : CapRealization D)

/-- The two side graphs are uniformly Lipschitz as functions of their
respective input and output heights. -/
def SideBound (e : Config Q A → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ c c',
    ‖(G.left c).pt - (G.left c').pt‖ ≤ C * |e c - e c'| ∧
    ‖(G.right c).pt - (G.right c').pt‖ ≤ C * |e (T.step c) - e (T.step c')|

theorem endpoint_bound {e : Config Q A → ℝ} (hs : G.SideBound e) :
    D.EndpointBound e := by
  obtain ⟨C, hc, h⟩ := hs
  refine ⟨5 * C, by positivity, ?_⟩
  intro c c' len i hi
  have hi' := hi.trans_eq len
  rw [G.observe c i hi, G.observe c' i hi']
  rw [G.length c, G.length c'] at len
  have hd : G.d c' = G.d c := by omega
  have h' := G.fixed c'
  rw [hd] at h' ⊢
  apply (phase_stability (G.left c) (G.left c') (G.right c) (G.right c') G.small
    (G.fixed c) h' G.exitVelocity i).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [mul_add]
  exact add_le_add (h c c').1 (h c c').2

include G in
theorem alternating : D.Alternating := by
  refine ⟨fun j => pole G.axis G.radius j.val, ?_⟩
  intro δ hδ
  obtain ⟨k, hk⟩ := (tail_tendsto.eventually (gt_mem_nhds hδ)).exists
  refine ⟨k + 2, ?_⟩
  intro c i hi left right
  have hi' := hi.trans_eq (D.block_length c)
  rw [D.block_length, G.length] at right
  have est := phase_middle (G.left c) (G.right c) G.small (G.fixed c) G.exitVelocity
    i k left right
  have bound := est.trans_lt hk
  rw [← G.observe c i hi'] at bound
  simpa only [ReturnData.block, orbitWord, List.getElem_map, List.getElem_range, parity]
    using bound

include G in
theorem compact [ProperSpace E] : IsCompact (closure D.coded) := by
  apply (isCompact_closedBall (0 : E × E) 2).of_isClosed_subset isClosed_closure
  apply closure_minimal _ Metric.isClosed_closedBall
  rintro y ⟨c, i, hi, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, G.observe c i hi]
  exact phase_bounded (G.left c) (G.right c) G.small (G.fixed c)
    (G.left_bound c) (G.right_bound c) G.speed i

end CapRealization
end Billiards.Entropy
