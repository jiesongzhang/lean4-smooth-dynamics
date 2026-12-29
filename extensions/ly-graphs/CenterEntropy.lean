import FiniteFlag
import SmoothDynamics.GraphDimension
open SmoothDynamics.GraphDimension

/-!
# Theorem D, center circles and the three positive exponents

`thin` is the singularity calculation on one center circle. `center_exact`
specializes the finite-flag formalism to the lifted volume. It uses partial
entropies of actual labels and the local dimensions of their conditional
laws. The two finite-flag formulas, the two multiplicity bounds, the
projection bound at level two, and the local product dimension statement
remain analytic inputs. The strict dimension gain follows from
`theoremD_of_slope_comparisons` when its hypotheses hold. No strict inequality on the fastest entropy is assumed.
-/

open MeasureTheory Filter Set ErgodicTheory.Entropy ErgodicTheory.Multifractal
open SmoothDynamics.GrowthTransport SmoothDynamics.LocalDimension
open SmoothDynamics.ConditionalTower SmoothDynamics.ConditionalPlaques
open SmoothDynamicsErgodic
open scoped ENNReal Topology

namespace InvariantGraphs.Center

open LedrappierYoung

/-- The typical set of any positive Jacobian exponent is null for arclength
on a circle whose iterated lengths are uniformly bounded. The arclength
measure need not be an invariant measure or a conditional probability. -/
theorem thin {L : Type*} [MeasurableSpace L] {ℓ : Measure L} {J : ℕ → L → ℝ}
    {C : ℝ} (hm : ∀ n, Measurable (J n))
    (hb : ∀ n, (∫⁻ x, ENNReal.ofReal (J n x) ∂ℓ) ≤ ENNReal.ofReal C) :
    ∀ᵐ x ∂ℓ, ∀ c : ℝ, 0 < c → ¬ HasRate (fun n => J n x) c := by
  let g (n : ℕ) (x : L) := ENNReal.ofReal (J n x)
  have hg (n : ℕ) : Measurable (g n) := (hm n).ennreal_ofReal
  have hi : (∫⁻ x, liminf (fun n => g n x) atTop ∂ℓ) ≤ ENNReal.ofReal C :=
    (lintegral_liminf_le hg).trans
      ((liminf_le_limsup).trans (limsup_le_of_le (h := Eventually.of_forall hb)))
  filter_upwards [ae_lt_top (Measurable.liminf hg)
    (hi.trans_lt ENNReal.ofReal_lt_top).ne] with x hx
  intro c hc h
  have hJ : Tendsto (fun n => J n x) atTop atTop := by
    apply (Real.tendsto_exp_atTop.comp
      (h.tendsto_log_div.pos_mul_atTop hc tendsto_natCast_atTop_atTop)).congr'
    filter_upwards [h.1, eventually_gt_atTop 0] with n hn hn'
    rw [Function.comp_apply, div_mul_cancel₀ _ (Nat.cast_pos.mpr hn').ne', Real.exp_log hn]
  exact hx.ne (ENNReal.tendsto_ofReal_atTop.comp hJ).liminf_eq

variable {Y : Type} [MetricSpace Y] [MeasurableSpace Y] [StandardBorelSpace Y]
  {ν : Measure Y} [IsProbabilityMeasure ν] {F : Y ≃ Y} {B L : ℕ → Label Y}
  {χ ρ δ ε : ℕ → ℝ} {a c s : ℝ}

/-- The fastest inverse flag has singleton atoms on a conull set, hence
zero first dimension and zero first entropy. The other inverse dimension
is computed using preservation of total entropy. Here `s = -χ_s`. -/
theorem inverse_flag (H : FlagFormula ν F.symm B 2 ρ ε)
    (hs : 0 < s) (hρ : ρ 2 = s) (hks : ksEntropy ν F.symm = (s : EReal))
    (hsingle : ∃ S : Set Y, (∀ᵐ y ∂ν, y ∈ S) ∧ InjOn (B 1).l S) :
    ε 1 = 0 ∧ flagEntropy ν F.symm B 1 = 0 ∧ ε 2 = 1 := by
  obtain ⟨S, hS, hj⟩ := hsingle
  obtain ⟨y, hy, hy', hsame, hex⟩ := (hS.and ((ae_ae_condExpKernel (B 1).le hS).and
    ((ae_same_label (μ := ν) (B 1).meas).and H.exact))).exists
  have hy₀ : ((B 1).law ν y) ({y} : Set Y)ᶜ = 0 := by
    apply mem_ae_iff.mp
    filter_upwards [hy', hsame] with z hz he
    exact hj hz hy he
  have hdim : ENNReal.ofReal (ε 1) ≤ dimH ({y} : Set Y) := by
    rw [← (hex 1 le_rfl (by decide)).2.1]
    exact iInf₂_le_of_le {y} hy₀ le_rfl
  rw [dimH_singleton, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hdim
  have he := le_antisymm hdim (show 0 ≤ ε 1 by simpa [H.zero] using H.nonneg 0 (by decide))
  have hz : flagEntropy ν F.symm B 0 = 0 := rfl
  have h₁ : flagEntropy ν F.symm B 1 = 0 := by
    simpa [hz, he, H.zero] using H.step 0 (by decide)
  have h₂ := EReal.coe_eq_coe_iff.mp (H.endpoint.trans hks)
  refine ⟨he, h₁, ?_⟩
  have hh := H.step 1 (by decide)
  change flagEntropy ν F.symm B 2 - _ = ρ 2 * (ε 2 - _) at hh
  rw [h₂, h₁, hρ, he, sub_zero, sub_zero] at hh
  exact mul_left_cancel₀ hs.ne' (hh.symm.trans (mul_one _).symm)

/-- Specialization of the forward flag. The second partial entropy and
the lower bound on the first follow from the last two multiplicities. -/
theorem forward_flag (H : FlagFormula ν F L 3 χ δ)
    (hc : 0 < c) (hsep : 2 * c < a)
    (h₁ : χ 1 = a) (h₂ : χ 2 = a - c) (h₃ : χ 3 = c)
    (hks : ksEntropy ν F = ((a + c : ℝ) : EReal))
    (hproj : flagEntropy ν F L 2 ≤ a)
    (hmid : δ 2 - δ 1 ≤ 1) (hlast : δ 3 - δ 2 ≤ 1) :
    let h := flagEntropy ν F L 1
    flagEntropy ν F L 2 = a ∧ c ≤ h ∧
    δ 2 - δ 1 = (a - h) / (a - c) ∧
    δ 3 = 2 + ((a - c)⁻¹ - a⁻¹) * (a - h) := by
  have ha : 0 < a := by linarith
  have hac : 0 < a - c := by linarith
  have hend := EReal.coe_eq_coe_iff.mp (H.endpoint.trans hks)
  have he := H.step 2 (by decide)
  change flagEntropy ν F L 3 - flagEntropy ν F L 2 = χ 3 * (δ 3 - δ 2) at he
  rw [hend, h₃] at he
  have h2 : flagEntropy ν F L 2 = a := by
    exact le_antisymm hproj (by linarith only [he, mul_le_mul_of_nonneg_left hlast hc.le])
  rw [h2] at he
  have h3 : δ 3 - δ 2 = 1 := by
    apply mul_left_cancel₀ hc.ne'
    linarith only [he]
  have h := H.step 1 (by decide)
  change flagEntropy ν F L 2 - flagEntropy ν F L 1 = χ 2 * (δ 2 - δ 1) at h
  rw [h2, h₂] at h
  refine ⟨h2, ?_, (eq_div_iff hac.ne').mpr (by rw [mul_comm, ← h]), ?_⟩
  · linarith only [h, mul_le_mul_of_nonneg_left hmid hac.le]
  · have hz : flagEntropy ν F L 0 = 0 := rfl
    have h1 : flagEntropy ν F L 1 = a * δ 1 := by
      simpa [H.zero, hz, h₁] using H.step 0 (by decide)
    have hi : δ 1 = flagEntropy ν F L 1 / a :=
      (eq_div_iff ha.ne').mpr (by rw [mul_comm, ← h1])
    have hj : δ 2 - δ 1 = (a - flagEntropy ν F L 1) / (a - c) :=
      (eq_div_iff hac.ne').mpr (by rw [mul_comm, ← h])
    calc
      δ 3 = 1 + (a - flagEntropy ν F L 1) / (a - c) + flagEntropy ν F L 1 / a := by
        linarith only [h3, hi, hj]
      _ = _ := by field_simp; ring

variable [BorelSpace Y] [SecondCountableTopology Y]

/-- The exact lifted-volume formula and its sharp upper bound. The strict
gain hypothesis is supplied by the C¹ dimension criterion in the joint application. The product input
is the ambient local dimension in terms of the two full flag dimensions. -/
theorem center_exact (H : FlagFormula ν F L 3 χ δ) (J : FlagFormula ν F.symm B 2 ρ ε)
    (hc : 0 < c) (hsep : 2 * c < a) (hs : 0 < s)
    (h₁ : χ 1 = a) (h₂ : χ 2 = a - c) (h₃ : χ 3 = c) (hρ : ρ 2 = s)
    (hks : ksEntropy ν F = ((a + c : ℝ) : EReal))
    (hksi : ksEntropy ν F.symm = (s : EReal))
    (hproj : flagEntropy ν F L 2 ≤ a)
    (hmid : δ 2 - δ 1 ≤ 1) (hlast : δ 3 - δ 2 ≤ 1)
    (hsingle : ∃ S : Set Y, (∀ᵐ y ∂ν, y ∈ S) ∧ InjOn (B 1).l S)
    (hprod : ∀ᵐ y ∂ν, HasLocalDimension ν y (δ 3 + ε 2))
    (hgain : ENNReal.ofReal 3 < lowerHD ν) :
    let h := flagEntropy ν F L 1
    let D := 3 + ((a - c)⁻¹ - a⁻¹) * (a - h)
    c ≤ h ∧ h < a ∧ Exact ν D ∧ 3 < D ∧ D ≤ 3 + c / a ∧
      (D = 3 + c / a ↔ h = c) ∧ (h = c ↔ δ 2 - δ 1 = 1) := by
  obtain ⟨_, hlo, hmid', hd⟩ := forward_flag H hc hsep h₁ h₂ h₃ hks hproj hmid hlast
  obtain ⟨_, _, hi⟩ := inverse_flag J hs hρ hksi hsingle
  let h := flagEntropy ν F L 1
  let D := 3 + ((a - c)⁻¹ - a⁻¹) * (a - h)
  have he : δ 3 + ε 2 = D := by rw [hd, hi]; unfold D h; ring
  rw [he] at hprod
  have hx : Exact ν D := ⟨hprod, dimensions_of_exact hprod⟩
  have hg : ENNReal.ofReal 3 < ENNReal.ofReal D := by
    rw [← hx.2.2]
    exact hgain.trans_le (le_iInf₂ fun E hE =>
      SmoothDynamics.GraphDimension.lowerHD_le_dimH (pos_iff_ne_zero.mpr hE))
  have hD : 3 < D := lt_of_not_ge (fun hle => hg.not_ge (ENNReal.ofReal_le_ofReal hle))
  have ha : 0 < a := by linarith
  have hac : 0 < a - c := by linarith
  have hw : 0 < (a - c)⁻¹ - a⁻¹ := sub_pos.mpr ((inv_lt_inv₀ ha hac).mpr (by linarith))
  have htop : h < a := by
    apply sub_pos.mp
    exact (mul_pos_iff_of_pos_left hw).mp (by unfold D at hD; linarith only [hD])
  have hmax : 3 + c / a = 3 + ((a - c)⁻¹ - a⁻¹) * (a - c) := by field_simp; ring
  refine ⟨hlo, htop, hx, hD, ?_, ?_, ?_⟩
  · rw [hmax]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_left hlo _) hw.le) _
  · rw [hmax, add_right_inj, mul_right_inj' hw.ne']
    exact sub_right_inj
  · rw [hmid', div_eq_iff hac.ne', one_mul]
    exact sub_right_inj.symm

end InvariantGraphs.Center
