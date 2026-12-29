import TheoremBBridge.Alignment
import TheoremBBridge.DiagonalDimension
import LedrappierYoung.RiemannianFormula
import LedrappierYoung.SingletonFlag

/-!
# Passing from tangent flags to factor profiles

A profile is indexed by the positive rates of the extension. A
repeated level keeps both entropy and conditional dimension constant.
Before the first positive rate of the base one uses point labels, with
zero entropy and zero dimension. Neither the empty spectrum nor a
vertical exponent ahead of every base exponent needs a special flag.
-/

open MeasureTheory Filter Set Bundle Manifold ErgodicTheory.Entropy
open InvariantGraphs InvariantGraphs.LedrappierYoung InvariantGraphs.SpectralOrder
open SmoothDynamics.LocalDimension

namespace LedrappierYoung

noncomputable section

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))
local notation "TX(" d "," X ")" => (fun x : X => TangentSpace I(d) x)

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ᵐ X}
    {k d q r : ℕ} [ChartedSpace V(d) X]
    {lam : Fin k → ℝ} {U : Set X}
    {W : ∀ x : X, Fin k → Submodule ℝ (TangentSpace I(d) x)}
    {L : ℕ → Label X} {δ χ : ℕ → ℝ}

namespace UnstableFlag

variable (H : UnstableFlag μ T U lam W r L δ)

include H in
/-- The full finite formula at the original tangent levels, including
the absence of transverse atoms when the dimension strictly increases. -/
theorem finite (ht : Ergodic T μ) :
    FlagFormula μ T.toEquiv L r (speed lam) δ := by
  let e := flagEntropy μ T.toEquiv L
  have he : e 0 = 0 := rfl
  have step (i : ℕ) (hi : i < r) :
      e (i+1) - e i = speed lam (i+1) * (δ (i+1) - δ i) := by
    rw [speed_succ lam i (hi.trans_le H.length)]
    exact (H.step ⟨i, hi.trans_le H.length⟩ ((H.positive _).mpr hi)).2.2
  refine ⟨H.zero, H.observations, H.endpoint, step, fun i hi => ?_, ?_, ?_, H.exact, ?_⟩
  · exact (H.step ⟨i, hi.trans_le H.length⟩ ((H.positive _).mpr hi)).1
  · refine H.endpoint.symm.trans ?_
    apply congrArg (fun a : ℝ => (a : EReal))
    calc
      e r = ∑ j ∈ Finset.range r, (e (j+1) - e j) := by
        rw [Finset.sum_range_sub, he, sub_zero]
      _ = _ := Finset.sum_congr rfl fun j hj => step j (Finset.mem_range.mp hj)
  · intro i hi
    calc
      δ i = ∑ j ∈ Finset.range i, (δ (j+1) - δ j) := by
        rw [Finset.sum_range_sub, H.zero, sub_zero]
      _ = _ := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have h := (Finset.mem_range.mp hj).trans_le hi
        exact ((div_eq_iff (speed_pos H.length H.positive _ (Nat.succ_pos _) h).ne').mpr
          ((step j h).trans (mul_comm _ _))).symm
  · intro i hi hi' hlt
    apply ObservationData.transverse_nullSingletonClass ht (H.nested i hi')
      (H.observations i hi hi'.le) (H.observations (i+1) (Nat.succ_pos _) hi')
    rw [← sub_pos, step i hi']
    exact mul_pos (speed_pos H.length H.positive _ (Nat.succ_pos _) hi') (sub_pos.mpr hlt)

/-- The unmodified flag with the same labels and partial entropies. -/
def profile (H : UnstableFlag μ T U lam W r L δ) :
    FactorProfile μ T.toEquiv r (speed lam) where
  label := L
  h := flagEntropy μ T.toEquiv L
  δ := δ
  h_zero := rfl
  δ_zero := H.zero
  obs := H.observations
  endpoint := H.endpoint
  ly := by
    rintro (_ | i) hi hi'
    · omega
    rw [Nat.add_sub_cancel, speed_succ lam i (Nat.lt_of_succ_le (hi'.trans H.length))]
    exact (H.step ⟨i, hi'.trans H.length⟩ ((H.positive _).mpr hi')).2.2
  dim := fun i hi hi' => TwoSided.at_center (H.exact.mono fun _ hx => (hx i hi hi').1)

/-- Choose the point label at zero even when the original flag places
no condition on the label there. -/
def level (L : ℕ → Label X) (i : ℕ) : Label X :=
  if i = 0 then Fast.points X else L i

/-- Insert all repeated levels in the base at once. -/
def aligned (H : UnstableFlag μ T U lam W r L δ) (ht : MeasurePreserving T μ μ)
    (A : Aligns lam r q χ) : FactorProfile μ T.toEquiv q χ where
  label := fun i => level L (index A.strict χ i)
  h := fun i => flagEntropy μ T.toEquiv L (index A.strict χ i)
  δ := fun i => δ (index A.strict χ i)
  h_zero := by rw [index_zero]; rfl
  δ_zero := by rw [index_zero, H.zero]
  obs := by
    intro i _ hi'
    by_cases he : index A.strict χ i = 0
    · rw [he]
      exact singleton_observation ht T.symm.measurable
    · rw [level, ite_eq_right he]
      exact H.observations _ (Nat.one_le_iff_ne_zero.mpr he) (A.bound hi')
  endpoint := by rw [A.last]; exact H.endpoint
  ly := by
    rintro (_ | i) hi hi'
    · omega
    rw [Nat.add_sub_cancel]
    rcases A.step i hi' with he | ⟨he, j, hj, hr⟩
    · rw [he, sub_self, sub_self, mul_zero]
    · have hp := (A.pos _ (Nat.succ_pos i) hi').trans_eq hr
      rw [he, ← hj, hr]
      exact (H.step j hp).2.2
  dim := by
    intro i _ hi'
    by_cases he : index A.strict χ i = 0
    · rw [he, H.zero]
      exact points_dimension
    · rw [level, ite_eq_right he]
      exact H.profile.dim _ (Nat.one_le_iff_ne_zero.mpr he) (A.bound hi')

@[simp] theorem aligned_last (ht : MeasurePreserving T μ μ) (A : Aligns lam r q χ) :
    (H.aligned ht A).δ q = δ r := by
  change δ (index A.strict χ q) = δ r
  rw [A.last]

theorem terminal_aligned (ht : MeasurePreserving T μ μ) (A : Aligns lam r q χ) :
    (H.aligned ht A).terminalLabel = H.profile.terminalLabel := by
  by_cases hq : q = 0
  · subst q
    have hr : r = 0 := A.last.symm.trans (index_zero _ _)
    simp only [FactorProfile.terminalLabel, hr, ite_true]
  · rw [FactorProfile.terminalLabel, ite_eq_right hq]
    change level L (index A.strict χ q) = _
    rw [A.last]
    rfl

end UnstableFlag

end
end LedrappierYoung
