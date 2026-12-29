module

public import InvariantGraphs.Projection

@[expose] public section

/-!
# Closed tubes defined by backward contraction

Membership is tested in the ambient metric at all backward times, so
these neighborhoods can be used without choosing measurable parametrizations.
-/

open Filter Set

namespace InvariantGraphs

variable {X M N : Type*} [MetricSpace X] [MetricSpace M] [MetricSpace N] {T : X ≃ X}

def Tube (T : X ≃ X) (t R : ℝ) (x : X) : Set X :=
  {y | ∀ i : ℕ, dist (T.symm^[i] x) (T.symm^[i] y) ≤ R * Real.exp (-t * i)}

def TubeGood (f : M ≃ M) (F : N ≃ N) (proj : N → M) (t R r : ℝ) (z : N) : Prop :=
  Set.InjOn proj (Tube F t R z) ∧ Tube f t r (proj z) ⊆ proj '' Tube F t R z

theorem isClosed_tube (hT : Continuous T.symm) (t R : ℝ) :
    IsClosed {p : X × X | p.2 ∈ Tube T t R p.1} := by
  change IsClosed {p : X × X | ∀ i : ℕ, dist (T.symm^[i] p.1) (T.symm^[i] p.2) ≤ R * Real.exp (-t * i)}
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_le
    (((hT.iterate i).comp continuous_fst).dist ((hT.iterate i).comp continuous_snd)) continuous_const

end InvariantGraphs
