module

public import PesinBridge.Tube
import SmoothDynamics.FastLeaves

/-!
# Countably many labels on one fast leaf

Strictly faster contraction controls the tail of each backward orbit
at any rational scale. A countable basis of the sequence space then
handles the finite initial segment. This yields a countable family
refining every tube neighborhood on the leaf, without requiring the
dynamics or the labels to be continuous.
-/

@[expose] public section

open Set Filter TopologicalSpace Metric
open SmoothDynamics.FastLeaves

namespace InvariantGraphs

variable {X Y : Type*} [MetricSpace X] [SecondCountableTopology X]

/-- Every positive tube about a point of the fast leaf contains that
point in a member of one countable family, fixed for the whole leaf. -/
theorem exists_countable_tube_basis (f : X ≃ X) (t : ℝ) (x : X) :
    ∃ D : Set (Set X), D.Countable ∧ ∀ z ∈ FastLeaf f t x, ∀ r : ℝ, 0 < r →
      ∃ U ∈ D, z ∈ U ∧ U ⊆ Tube f t r z := by
  obtain ⟨B, hB⟩ := exists_seq_basis (ℕ → X)
  let o (y : X) (n : ℕ) := f.symm^[n] y
  let U (i : ℚ × ℕ × ℕ) := {y : X | o y ∈ B i.2.2 ∧
    ∀ n ≥ i.2.1, dist (o x n) (o y n) < (i.1 : ℝ) * Real.exp (-t * n)}
  refine ⟨range U, countable_range U, ?_⟩
  intro z hz r hr
  obtain ⟨q, hq, hqr⟩ := exists_rat_btwn (half_pos hr)
  have hz' : z ∈ leaf f t x := mem_iff_exp_bound.mpr hz
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (eventually_dist_lt hz' hq (R := fun n => (q : ℝ) * Real.exp (-t * n))
      (.of_forall fun _ => le_rfl))
  let V := ⋂ n : Fin N, {w : ℕ → X | w n ∈ ball (o z n) (r * Real.exp (-t * n.val))}
  have hV : IsOpen V :=
    isOpen_iInter_of_finite fun n => isOpen_ball.preimage (continuous_apply n.val)
  have ho : o z ∈ V :=
    mem_iInter.mpr fun _ => mem_ball_self (mul_pos hr (Real.exp_pos _))
  obtain ⟨_, ⟨k, rfl⟩, hk, hsub⟩ := hB.exists_subset_of_mem_open ho hV
  refine ⟨U (q, N, k), mem_range_self _, ⟨hk, hN⟩, ?_⟩
  intro y hy n
  by_cases hn : n < N
  · have hb := mem_iInter.mp (hsub hy.1) ⟨n, hn⟩
    rw [dist_comm]
    exact (mem_ball.mp hb).le
  · have hn' := le_of_not_gt hn
    refine (dist_triangle_left _ _ (o x n)).trans ?_
    have hq' := mul_lt_mul_of_pos_right hqr (Real.exp_pos (-t * n))
    exact ((add_lt_add (hN n hn') (hy.2 n hn')).le).trans (by linarith)

/-- A label containing a tube around every point of S takes at most
countably many values on S along any one fast leaf. -/
theorem countable_fast_labels (f : X ≃ X) (t : ℝ) (x : X) (a : X → Y) (S : Set X)
    (hinner : ∀ z ∈ S, ∃ r : ℝ, 0 < r ∧ Tube f t r z ⊆ {w | a w = a z}) :
    (a '' (S ∩ FastLeaf f t x)).Countable := by
  obtain ⟨D, hD, hbase⟩ := exists_countable_tube_basis f t x
  let Z := a '' (S ∩ FastLeaf f t x)
  have H (b : Z) : ∃ U : D, U.val.Nonempty ∧ ∀ w ∈ U.val, a w = b.val := by
    obtain ⟨z, ⟨hz, hz'⟩, he⟩ := b.property
    obtain ⟨r, hr, hinner'⟩ := hinner z hz
    obtain ⟨U, hU, hzu, hsub⟩ := hbase z hz' r hr
    refine ⟨⟨U, hU⟩, ⟨z, hzu⟩, fun w hw => ?_⟩
    exact (show a w = a z from hinner' (hsub hw)).trans he
  choose B hB hconst using H
  have hi : Function.Injective B := by
    intro b c hbc
    obtain ⟨w, hw⟩ := hB b
    exact Subtype.ext ((hconst b w hw).symm.trans (hconst c w (hbc ▸ hw)))
  let : Countable D := hD.to_subtype
  exact hi.countable

end InvariantGraphs
