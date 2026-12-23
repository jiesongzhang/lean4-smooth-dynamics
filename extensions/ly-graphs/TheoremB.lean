import TheoremBBridge.FactorComparison
import TheoremBBridge.FactorDimension
import TheoremBBridge.ConditionalBalls
import GeometricBound
import SmoothDynamicsErgodic.ExactDimension

/-!
# Theorem B. Partial entropy and dimension under a factor map

The two entropy profiles are one-step suprema for measurable labels, with
local dimensions for the very same conditional laws. The labels need not
come from a graph. `FactorFlag.ofGeometry` builds these profiles from the
geometric hypotheses of `GeometricBound.Geometry` and local projection of
plaques. Empty lists of positive rates are also allowed.

This proves the comparison conditional on the flag data. Producing these
data from unrestricted smooth dynamics, and the Barreira–Pesin–Schmeling
local product formula used for the hyperbolic equality, are separate inputs.
-/

open MeasureTheory Set Filter Metric ErgodicTheory.Entropy ErgodicTheory.Multifractal
open SmoothDynamics.LocalDimension SmoothDynamics.ConditionalPlaques
open scoped Topology ENNReal NNReal

namespace InvariantGraphs

noncomputable section

section Profile

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [StandardBorelSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ X}
  {q : ℕ} {χ : ℕ → ℝ} {A : ℕ → Label X}

/-- The one-sided inputs to the comparison, indexed by the positive
exponents upstairs. Repeated levels downstairs are permitted. -/
structure FactorProfile (μ : Measure X) [IsProbabilityMeasure μ]
    (T : X ≃ X) (q : ℕ) (χ : ℕ → ℝ) where
  label : ℕ → Label X
  h : ℕ → ℝ
  δ : ℕ → ℝ
  h_zero : h 0 = 0
  δ_zero : δ 0 = 0
  obs : ∀ i, 1 ≤ i → i ≤ q → ObservationData μ T (label i) (h i)
  endpoint : (h q : EReal) = ksEntropy μ T
  ly : ∀ i, 1 ≤ i → i ≤ q →
    h i - h (i - 1) = χ i * (δ i - δ (i - 1))
  dim : ∀ i, 1 ≤ i → i ≤ q → ∀ᵐ x ∂μ, HasLocalDimension ((label i).law μ x) x (δ i)

/-- When the list of exponents is empty the endpoint identification is
exactly the vanishing of KS entropy. No positive-rate partition is needed. -/
def FactorProfile.empty (h : ksEntropy μ T = 0) (χ : ℕ → ℝ) : FactorProfile μ T 0 χ where
  label := fun _ => ⟨X, inferInstance, inferInstance, id, measurable_id⟩
  h := fun _ => 0
  δ := fun _ => 0
  h_zero := rfl
  δ_zero := rfl
  endpoint := by rw [h, EReal.coe_zero]
  obs := fun i hi hi' => by omega
  ly := fun i hi hi' => by omega
  dim := fun i hi hi' => by omega

/-- Under the successive conditional mass comparisons one can derive
the entire profile, including its endpoint, from a family of labels. -/
def FactorProfile.ofGeometry (G : GeometricBound.Geometry μ T A q χ)
    (hT : Ergodic T μ) (hq : 1 ≤ q) (hχ : ∀ i, 1 ≤ i → i ≤ q → 0 < χ i) :
    FactorProfile μ T q χ where
  label := A
  h := dimProfile (GeometricBound.entropy μ T A)
  δ := dimProfile ((G.rates hT hq).realize hχ).choose
  h_zero := rfl
  δ_zero := rfl
  obs := by
    intro i hi hi'
    simp only [dimProfile, ite_eq_right (Nat.ne_of_gt hi)]
    exact G.observations hT hq i hi hi'
  endpoint := by
    simp only [dimProfile, ite_eq_right (Nat.ne_of_gt hq)]
    exact G.last hT hq
  ly := ((G.rates hT hq).realize hχ).choose_spec.2
  dim := by
    intro i hi hi'
    simp only [dimProfile, ite_eq_right (Nat.ne_of_gt hi)]
    exact ((G.rates hT hq).realize hχ).choose_spec.1 i hi hi'

end Profile

variable {M N : Type} [MetricSpace M] [MetricSpace N]
  [MeasurableSpace M] [MeasurableSpace N] [StandardBorelSpace M] [StandardBorelSpace N]
  {m : Measure M} {ν : Measure N} [IsProbabilityMeasure m] [IsProbabilityMeasure ν]
  {π : N → M} {F : N ≃ N} {f : M ≃ M}

/-- The profiles are linked by a Lipschitz measure-preserving factor
and by the positive mass of the observed base label at each cut. -/
structure FactorFlag (ν : Measure N) (m : Measure M)
    [IsProbabilityMeasure m] [IsProbabilityMeasure ν]
    (F : N ≃ N) (f : M ≃ M) (π : N → M) where
  up_inv : MeasurePreserving F ν ν
  base_inv : MeasurePreserving f m m
  factor : MeasurePreserving π ν m
  intertwines : Function.Semiconj π F f
  L : ℝ≥0
  lip : LipschitzWith L π
  q : ℕ
  χ : ℕ → ℝ
  pos : ∀ i, 1 ≤ i → i ≤ q → 0 < χ i
  dec : ∀ i, 1 ≤ i → i < q → χ (i + 1) < χ i
  up : FactorProfile ν F q χ
  base : FactorProfile m f q χ
  observed : ∀ i, 1 ≤ i → i ≤ q → ∀ᵐ z ∂ν,
    0 < ((up.label i).law ν z).real {w | (base.label i).l (π w) = (base.label i).l (π z)}

namespace FactorFlag

/-- A constructor with neither entropy nor dimension numbers as arguments.
The labels upstairs project locally to plaques on which the base label
is locally constant. The labels and geometry may vary with the cut. -/
def ofGeometry [BorelSpace N] [SecondCountableTopology N]
    {U : ℕ → Label N} {B : ℕ → Label M} {q : ℕ} {χ : ℕ → ℝ} {K : ℝ≥0}
    (hF : Ergodic F ν) (hf : Ergodic f m) (hp : MeasurePreserving π ν m)
    (h : Function.Semiconj π F f) (hl : LipschitzWith K π)
    (hq : 1 ≤ q) (hχ : ∀ i, 1 ≤ i → i ≤ q → 0 < χ i)
    (hdec : ∀ i, 1 ≤ i → i < q → χ (i + 1) < χ i)
    (GU : GeometricBound.Geometry ν F U q χ) (GB : GeometricBound.Geometry m f B q χ)
    (P : ℕ → N → Set M)
    (hproject : ∀ i, 1 ≤ i → i ≤ q → ∀ᵐ z ∂ν,
      ∀ᶠ w in 𝓝[{w | (U i).l w = (U i).l z}] z, π w ∈ P i z)
    (hconst : ∀ i, 1 ≤ i → i ≤ q → ∀ᵐ z ∂ν,
      {y | (B i).l y = (B i).l (π z)} ∈ 𝓝[P i z] (π z)) :
    FactorFlag ν m F f π where
  up_inv := hF.toMeasurePreserving
  base_inv := hf.toMeasurePreserving
  factor := hp
  intertwines := h
  L := K
  lip := hl
  q := q
  χ := χ
  pos := hχ
  dec := hdec
  up := FactorProfile.ofGeometry GU hF hq hχ
  base := FactorProfile.ofGeometry GB hf hq hχ
  observed := fun i hi hi' => ae_projected_mass_pos (b := (B i).l) (U i).meas
    hl.continuous (hproject i hi hi') (hconst i hi hi')

variable (P : FactorFlag ν m F f π)

/-- Relative entropy computed from the actual KS entropies. -/
def relative (_P : FactorFlag ν m F f π) : ℝ :=
  (ksEntropy ν F).toReal - (ksEntropy m f).toReal

def defect (i : ℕ) : ℝ := P.relative + P.base.h i - P.up.h i

/-- The boundary term `relative / χ 1` is essential for non-graph factors. -/
def gain : ℝ :=
  if P.q = 0 then 0 else P.relative / P.χ 1 +
    ∑ i ∈ Finset.Ico 1 P.q, ((P.χ (i + 1))⁻¹ - (P.χ i)⁻¹) * P.defect i

theorem relative_nonneg : 0 ≤ P.relative := by
  have h := ksEntropy_le_of_isFactorMap
    ⟨P.factor, P.base_inv.measurable, P.intertwines.comp_eq⟩ P.up_inv P.base_inv
  rw [← P.up.endpoint, ← P.base.endpoint] at h
  rw [relative, ← P.up.endpoint, ← P.base.endpoint, EReal.toReal_coe, EReal.toReal_coe]
  exact sub_nonneg.mpr (EReal.coe_le_coe_iff.mp h)

theorem defect_nonneg (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ P.q) : 0 ≤ P.defect i := by
  have hfin := P.up.endpoint.symm.trans_ne (EReal.coe_ne_top _)
  have h := ObservationData.factor_le P.up_inv P.base_inv P.factor P.intertwines
    (P.up.obs i hi hi') (P.base.obs i hi hi') hfin (P.observed i hi hi')
  rw [defect, add_comm]
  exact sub_nonneg.mpr h

theorem defect_zero : P.defect 0 = P.relative := by
  rw [defect, P.up.h_zero, P.base.h_zero, add_zero, sub_zero]

theorem defect_last : P.defect P.q = 0 := by
  rw [defect, relative, ← P.up.endpoint, ← P.base.endpoint, EReal.toReal_coe,
    EReal.toReal_coe, sub_add_cancel, sub_self]

theorem gain_nonneg : 0 ≤ P.gain := by
  unfold gain
  split
  · exact le_rfl
  next h =>
    refine add_nonneg (div_nonneg P.relative_nonneg (P.pos 1 le_rfl (by omega)).le) ?_
    refine Finset.sum_nonneg fun i hi => ?_
    obtain ⟨l, u⟩ := Finset.mem_Ico.mp hi
    exact mul_nonneg (sub_nonneg.mpr (inv_anti₀ (P.pos (i + 1) (by omega) u)
      (P.dec i l u).le)) (P.defect_nonneg i l u.le)

/-- Summation by parts using the running quantity
`δᵘᵖ_i - δᵇᵃˢᵉ_i + D_i / χ_i`. The last defect vanishes and the first
boundary value is the relative entropy divided by the largest rate. -/
theorem dimension_identity : P.up.δ P.q - P.base.δ P.q = P.gain := by
  by_cases hq : P.q = 0
  · rw [gain, ite_eq_left hq, congrArg P.up.δ hq, congrArg P.base.δ hq,
      P.up.δ_zero, P.base.δ_zero, sub_zero]
  have hq' : 1 ≤ P.q := Nat.one_le_iff_ne_zero.mpr hq
  let g i := P.up.δ i - P.base.δ i + P.defect i / P.χ i
  have hstep (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ P.q) :
      g i = P.up.δ (i - 1) - P.base.δ (i - 1) + P.defect (i - 1) / P.χ i := by
    have hχ := (P.pos i hi hi').ne'
    unfold g defect
    field_simp
    linarith only [P.up.ly i hi hi', P.base.ly i hi hi']
  have h1 : g 1 = P.relative / P.χ 1 := by
    rw [hstep 1 le_rfl hq', Nat.sub_self, P.up.δ_zero, P.base.δ_zero, P.defect_zero,
      sub_zero, zero_add]
  have hend : g P.q = P.up.δ P.q - P.base.δ P.q := by
    unfold g
    rw [P.defect_last, zero_div, add_zero]
  have hsum : (∑ i ∈ Finset.Ico 1 P.q, ((P.χ (i + 1))⁻¹ - (P.χ i)⁻¹) * P.defect i) =
      g P.q - g 1 := by
    rw [← Finset.sum_Ico_sub g hq']
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hstep (i + 1) (by omega) (Finset.mem_Ico.mp hi).2, Nat.add_sub_cancel]
    unfold g
    ring
  rw [gain, ite_eq_right hq, hsum, hend, h1, add_sub_cancel]

variable [BorelSpace M] [BorelSpace N] [SecondCountableTopology M] [SecondCountableTopology N]

/-- Each individual threshold gives a dimension comparison. The
conditioning uses exactly the labels from the partial entropy comparison. -/
theorem cut_bound (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ P.q)
    {d : ℝ} (hd : ENNReal.ofReal d ≤ lowerHD m) :
    ENNReal.ofReal (d + P.up.δ i - P.base.δ i) ≤ lowerHD ν := by
  let A := P.up.label i
  let B := P.base.label i
  let e := A.exp ν (B.pull π P.factor.measurable)
  have hu := A.disintegration ν
  have hb := B.disintegration m
  have hlabel : LabelBound π (A.law ν) (B.law m) e.observed := by
    intro z
    change (A.law ν z).real {w | B.l (π w) = B.l (π z)} ≤ _
    let := hu.finite z
    exact measureReal_mono fun w hw => B.constant m (π w) (π z) hw
  have D : LocalData ν π (A.law ν) (B.law m) e.observed (P.up.δ i) (P.base.δ i) := {
    σ_finite := hu.finite
    τ_finite := hb.finite
    p_measurable := e.measurable
    σ_measurable := fun r => hu.ball_measurable r
    τ_measurable := fun r => (hb.ball_measurable r).comp P.factor.measurable
    mass_pos := hu.mass_pos_of_projection hb P.factor.measurable P.factor.map_eq
    dim_up := (P.up.dim i hi hi').mono fun _ hx => hx.2
    dim_base := by
      apply ae_of_ae_map (p := fun x => Tendsto
        (fun r : ℝ => Real.log ((B.law m x).real (ball x r)) / Real.log r)
        (𝓝[>] 0) (𝓝 (P.base.δ i))) P.factor.measurable.aemeasurable
      rw [P.factor.map_eq]
      exact (P.base.dim i hi hi').mono fun _ hx => hx.2 }
  exact lemma_3_2_lower P.lip P.factor.map_eq hd hu hb hlabel D (P.observed i hi hi')

/-- The one-sided comparison, valid for neutral directions, an empty
positive flag, and even an infinite lower Hausdorff dimension. -/
theorem lower_bound : lowerHD m + ENNReal.ofReal P.gain ≤ lowerHD ν := by
  have hproj : lowerHD m ≤ lowerHD ν := by
    rw [← P.factor.map_eq]
    exact SmoothDynamics.GraphDimension.lowerHD_map_le_of_lipschitz P.lip
  by_cases hq : P.q = 0
  · simpa only [gain, ite_eq_left hq, ENNReal.ofReal_zero, add_zero] using hproj
  by_cases htop : lowerHD m = ∞
  · rw [htop, top_add]
    rwa [htop] at hproj
  have hd := P.cut_bound P.q (Nat.one_le_iff_ne_zero.mpr hq) le_rfl
    (d := (lowerHD m).toReal) ENNReal.ofReal_toReal_le
  rwa [add_sub_assoc, P.dimension_identity,
    ENNReal.ofReal_add ENNReal.toReal_nonneg P.gain_nonneg, ENNReal.ofReal_toReal htop] at hd

/-- Finite equality of lower dimensions forces zero relative entropy
and equality of the entropy profiles throughout this time direction.
Apply to either flag in Theorem B. -/
theorem entropy_eq_of_equal_lowerHD (hfin : lowerHD m ≠ ∞) (heq : lowerHD ν = lowerHD m) :
    P.relative = 0 ∧ ∀ i, 1 ≤ i → i ≤ P.q → P.up.h i = P.base.h i := by
  have hz : P.gain = 0 := by
    refine le_antisymm (le_of_not_gt fun h => ?_) P.gain_nonneg
    have hlt := ENNReal.lt_add_right hfin (ENNReal.ofReal_pos.mpr h).ne'
    exact hlt.not_ge (P.lower_bound.trans heq.le)
  by_cases hq : P.q = 0
  · have hR := P.defect_last
    rw [hq, P.defect_zero] at hR
    exact ⟨hR, fun i hi hi' => by omega⟩
  rw [gain, ite_eq_right hq] at hz
  let term i := ((P.χ (i + 1))⁻¹ - (P.χ i)⁻¹) * P.defect i
  have hweight (i : ℕ) (hi : i ∈ Finset.Ico 1 P.q) :
      0 < (P.χ (i + 1))⁻¹ - (P.χ i)⁻¹ := by
    obtain ⟨l, u⟩ := Finset.mem_Ico.mp hi
    exact sub_pos.mpr ((inv_lt_inv₀ (P.pos i l u.le) (P.pos (i+1) (by omega) u)).mpr
      (P.dec i l u))
  have hnn (i : ℕ) (hi : i ∈ Finset.Ico 1 P.q) : 0 ≤ term i := by
    obtain ⟨l, u⟩ := Finset.mem_Ico.mp hi
    exact mul_nonneg (hweight i hi).le (P.defect_nonneg i l u.le)
  have hsum := Finset.sum_nonneg hnn
  have hχ := P.pos 1 le_rfl (Nat.one_le_iff_ne_zero.mpr hq)
  have hR : P.relative = 0 := by
    by_contra h
    have hpos := div_pos (lt_of_le_of_ne P.relative_nonneg (Ne.symm h)) hχ
    exact (add_pos_of_pos_of_nonneg hpos hsum).ne' hz
  rw [hR, zero_div, zero_add] at hz
  have hterms := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hz
  refine ⟨hR, fun i hi hi' => ?_⟩
  have hd : P.defect i = 0 := by
    rcases hi'.eq_or_lt with rfl | hlt
    · exact P.defect_last
    have hi'' := Finset.mem_Ico.mpr ⟨hi, hlt⟩
    exact (mul_eq_zero.mp (hterms i hi'')).resolve_left (hweight i hi'').ne'
  rw [defect, hR, zero_add] at hd
  exact (sub_eq_zero.mp hd).symm

end FactorFlag

variable [BorelSpace M] [BorelSpace N] [SecondCountableTopology M] [SecondCountableTopology N]

/-- Theorem B for a factor and flags in the two time directions. The
conclusion includes nonnegativity of every defect and both endpoint
identities. No local product formula is needed for the lower bound. -/
theorem theoremB (P : FactorFlag ν m F f π) (Q : FactorFlag ν m F.symm f.symm π) :
    (∀ i, 1 ≤ i → i ≤ P.q → 0 ≤ P.defect i) ∧ P.defect P.q = 0 ∧
    (∀ i, 1 ≤ i → i ≤ Q.q → 0 ≤ Q.defect i) ∧ Q.defect Q.q = 0 ∧
    lowerHD m + ENNReal.ofReal (max P.gain Q.gain) ≤ lowerHD ν := by
  refine ⟨P.defect_nonneg, P.defect_last, Q.defect_nonneg, Q.defect_last, ?_⟩
  rw [ENNReal.ofReal_max, add_max]
  exact max_le P.lower_bound Q.lower_bound

/-- Hyperbolic part of Theorem B conditional on the two local dimension
identities of Barreira–Pesin–Schmeling. The Hausdorff dimensions here use
the infimum over full-measure sets. -/
theorem theoremB_exact (P : FactorFlag ν m F f π) (Q : FactorFlag ν m F.symm f.symm π)
    (hu : ∀ᵐ z ∂ν, HasLocalDimension ν z (P.up.δ P.q + Q.up.δ Q.q))
    (hb : ∀ᵐ x ∂m, HasLocalDimension m x (P.base.δ P.q + Q.base.δ Q.q)) :
    measureDimH ν = measureDimH m + ENNReal.ofReal P.gain + ENNReal.ofReal Q.gain ∧
    measureLowerDimH ν = measureDimH ν ∧ measureLowerDimH m = measureDimH m := by
  obtain ⟨hν, hν'⟩ := SmoothDynamicsErgodic.dimensions_of_exact hu
  obtain ⟨hm, hm'⟩ := SmoothDynamicsErgodic.dimensions_of_exact hb
  have hpos : 0 ≤ P.base.δ P.q + Q.base.δ Q.q := by
    obtain ⟨x, hx⟩ := hb.exists
    apply ge_of_tendsto hx.2
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with r hr
    exact div_nonneg_of_nonpos (Real.log_nonpos measureReal_nonneg measureReal_le_one)
      (Real.log_neg hr.1 hr.2).le
  refine ⟨?_, hν'.trans hν.symm, hm'.trans hm.symm⟩
  rw [hν, hm, ← ENNReal.ofReal_add hpos P.gain_nonneg,
    ← ENNReal.ofReal_add (add_nonneg hpos P.gain_nonneg) Q.gain_nonneg,
    ← P.dimension_identity, ← Q.dimension_identity]
  congr 1
  ring

end
end InvariantGraphs
