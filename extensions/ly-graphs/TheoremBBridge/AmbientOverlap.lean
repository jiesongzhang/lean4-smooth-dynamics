import TheoremBBridge.AmbientMass
import TheoremBBridge.ConditionalBalls

/-!
# One-sided counting inside local pieces of an atom

Only an upper bound on the mass of the union of words is needed. The
overlap estimate can therefore be local to the conditional plaque.
We take countably many open patches in each fibre separately, avoiding
any measurable choice of radii for the local geometry.
-/

open MeasureTheory Filter Metric Set ErgodicTheory.Multifractal
open SmoothDynamics.GrowthTransport SmoothDynamics.LocalDimension
open SmoothDynamics.ConditionalPlaques SmoothDynamics.ConditionalTower
open SmoothDynamics.Subordinate SmoothDynamicsErgodic LedrappierYoung
open scoped Topology ENNReal NNReal

namespace InvariantGraphs.TwoSided.Counting

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {S : Set X} {A : Label X} {P : ℕ → Block X} {r s : ℕ → ℝ}

/-- Local geometry is tested on centres. The witnesses of a match
may belong to the whole patch S, even outside the atom of A. -/
def LeafOverlap (μ : Measure X) (S : Set X) (A : Label X) (P : ℕ → Block X)
    (r s : ℕ → ℝ) : Prop :=
  ∀ᵐ x ∂μ, x ∈ S → ∃ U ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ y ∈ S ∩ U, ∀ z ∈ S ∩ U,
    A.l y = A.l x → A.l z = A.l x →
    Match S (r n) (fun u v => (P n).read u = (P n).read v) y z → dist z y < s n

theorem LeafOverlap.upper (H : LeafOverlap μ S A P r s) (hS : MeasurableSet S) :
    ∀ᵐ x ∂μ, x ∈ S → ∀ᶠ n in atTop, μ.real (seen S (P n) (r n) x) ≤
      loss n * (A.law μ x).real (ball x (s n)) := by
  let R n := seen S (P n) (r n)
  let E := {x | x ∈ S → ∀ᶠ n in atTop, μ.real (R n x) ≤
    loss n * (A.law μ x).real (ball x (s n))}
  have hE : MeasurableSet E := by
    rw [show E = Sᶜ ∪ ⋃ k : ℕ, ⋂ n ≥ k, {x | μ.real (R n x) ≤
      loss n * (A.law μ x).real (ball x (s n))} by
        ext x
        simp only [E, mem_ofPred_eq, imp_iff_not_or, eventually_atTop, mem_union, mem_compl_iff,
          mem_iUnion, mem_iInter]]
    refine hS.compl.union (.iUnion fun k => .iInter fun n => .iInter fun _ => ?_)
    exact measurableSet_le
      (measurable_measure_prodMk_left (ν := μ) (seen_joint _ _ _)).ennreal_toReal
      (measurable_const.mul ((A.disintegration μ).ball_measurable (s n)))
  rw [ae_iff]
  change μ Eᶜ = 0
  rw [← (A.disintegration μ).total _ hE.compl]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [ae_ae_condExpKernel A.le H, ae_same_label (μ := μ) A.meas]
    with x hH hx
  let σ := law μ A.l x
  obtain ⟨B, hB, _, hb⟩ := TopologicalSpace.exists_countable_basis X
  have := hB.to_subtype
  let D (i : B) := S ∩ i.val ∩ {y | A.l y = A.l x}
  have all : ∀ᵐ y ∂σ, ∀ i : B, Incidence (D i) (fun n => (P n).read)
      (fun n => (P n).read) R r s → y ∈ D i →
      ∀ᶠ n in atTop, μ.real (R n y) ≤ loss n * σ.real (ball y (s n)) :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun hi => Incidence.upper hi
  refine ae_iff.mp (show ∀ᵐ y ∂σ, y ∈ E from ?_)
  filter_upwards [all, hH, hx] with y hy hhy he
  intro hys
  obtain ⟨U, hu, hloc⟩ := hhy hys
  obtain ⟨V, hv, hyv, hsub⟩ := hb.mem_nhds_iff.mp hu
  let i : B := ⟨V,hv⟩
  rw [A.constant μ y x he]
  refine hy i ?_ ⟨⟨hys, hyv⟩, he⟩
  refine ⟨(hS.inter (hb.isOpen hv).measurableSet).inter (A.meas (measurableSet_singleton _)),
    fun n => (P n).meas, fun n => (P n).meas, fun n => seen_joint _ _ _, ?_, ?_⟩
  · exact .of_forall fun _ _ _ u h dist _ e => ⟨u, h.1.1, dist, e⟩
  filter_upwards [hloc] with n hn u hu v hv z hz hz'
  exact hn u ⟨hu.1.1, hsub hu.1.2⟩ v ⟨hv.1.1, hsub hv.1.2⟩
    (hu.2.trans he.symm) (hv.2.trans he.symm) (match_seen hz hz')

end InvariantGraphs.TwoSided.Counting
