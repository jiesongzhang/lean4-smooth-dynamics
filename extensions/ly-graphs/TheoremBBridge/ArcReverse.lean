import TheoremDTorus

/-!
# Reversing the linear model and the controlled perturbation

Reversing the order of the columns makes the stable direction the
last coordinate for the inverse map. Inversion is continuous at the
fixed linear model in operator norm. The frame action is inverted
at the image point.
-/

open MeasureTheory Manifold Bundle Filter Set
open scoped Topology Manifold ContDiff
open RenormalisationCLT.Pesin LedrappierYoung.StrongArc LedrappierYoung.StrongArc.Cone

namespace LedrappierYoung.Vertical.ProjectiveModel

noncomputable section

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "TX(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

private def reverseCoords : Coeff ≃L[ℝ] Coeff where
  toFun p i := p i.rev
  invFun p i := p i.rev
  left_inv p := funext fun i => congrArg p (Fin.rev_rev i)
  right_inv p := funext fun i => congrArg p (Fin.rev_rev i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := continuous_pi fun i => continuous_apply i.rev
  continuous_invFun := continuous_pi fun i => continuous_apply i.rev

def reverseBasis (b : Coeff ≃L[ℝ] W) : Coeff ≃L[ℝ] W := reverseCoords.trans b

def revRates (r : Fin 3 → ℝ) (i : Fin 3) := (r i.rev)⁻¹

theorem column_reverseBasis (b : Coeff ≃L[ℝ] W) (i : Fin 3) :
    column (reverseBasis b) i = column b i.rev := by
  change b (reverseCoords (Pi.single i 1)) = b (Pi.single i.rev 1)
  apply congrArg b
  funext j
  change (Pi.single i 1 : Coeff) j.rev = (Pi.single i.rev 1 : Coeff) j
  simp only [Pi.single_apply, Fin.rev_eq_iff]

theorem row_reverseBasis (b : Coeff ≃L[ℝ] W) (i : Fin 3) :
    row (reverseBasis b) i = row b i.rev := by
  ext
  rfl

theorem reverse_data (b : Coeff ≃L[ℝ] W) (A : W ≃L[ℝ] W)
    (r : Fin 3 → ℝ) (hA : ∀ i, A (column b i) = r i • column b i)
    (hu : ∀ i, ‖column b i‖ = 1) (hs : |r 0| < 1) (hc : r 1 = 1) (hf : 1 < |r 2|) :
    (∀ i, A.symm (column (reverseBasis b) i) = revRates r i • column (reverseBasis b) i) ∧
    (∀ i, ‖column (reverseBasis b) i‖ = 1) ∧
    |revRates r 0| < 1 ∧ |revRates r 1| = 1 ∧ 1 < |revRates r 2| := by
  have hn (i : Fin 3) : r i ≠ 0 := by
    intro hz
    have h := hA i
    rw [hz, zero_smul, ← map_zero A] at h
    exact (norm_ne_zero_iff.mp ((hu i).trans_ne one_ne_zero)) (A.injective h)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    apply A.injective
    rw [column_reverseBasis, A.apply_symm_apply, map_smul, hA, revRates,
      inv_smul_smul₀ (hn _)]
  · intro i
    rw [column_reverseBasis, hu]
  · change |(r 2)⁻¹| < 1
    rw [abs_inv]
    simpa using (inv_lt_inv₀ (zero_lt_one.trans hf) zero_lt_one).mpr hf
  · change |(r 1)⁻¹| = 1
    rw [hc, inv_one, abs_one]
  · change 1 < |(r 0)⁻¹|
    rw [abs_inv]
    simpa using (inv_lt_inv₀ zero_lt_one (abs_pos.mpr (hn 0))).mpr hs

variable {M : Type} [MetricSpace M] [ChartedSpace E(3) M] [IsManifold I(3) ∞ M]
    [RiemannianBundle TX(3,M)] (Q : SmoothFrame 3 M W)

theorem reverse_observation (b : Coeff ≃L[ℝ] W) (f : M ≃ₘ^2⟮I(3), I(3)⟯ M)
    {C : ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}
    (hL : InvariantTangentLine 3 f C) (hiL : InvariantTangentLine 3 f.symm C) (x : M) :
    dist (Q.observation (f := C1PlusHolderDiffeo.ofContMDiffTwo f.symm) hiL x)
      (antipodes (column (reverseBasis b) 2)) =
    dist (Q.observation (f := C1PlusHolderDiffeo.ofContMDiffTwo f) hL x)
      (antipodes (column b 0)) := by
  rw [column_reverseBasis]
  rfl

variable [FiniteDimensional ℝ W]

theorem reverse_action (f : M ≃ₘ^2⟮I(3), I(3)⟯ M) (x : M) :
    Q.action (C1PlusHolderDiffeo.ofContMDiffTwo f.symm) (f x) =
      (Q.action (C1PlusHolderDiffeo.ofContMDiffTwo f) x).symm := by
  let g := C1PlusHolderDiffeo.ofContMDiffTwo f
  let h := C1PlusHolderDiffeo.ofContMDiffTwo f.symm
  ext v
  obtain ⟨w, rfl⟩ := (Q.action g x).surjective v
  change Q.action h (f x) (Q.action g x w) = (Q.action g x).symm (Q.action g x w)
  rw [ContinuousLinearEquiv.symm_apply_apply]
  have he : Q.q (f.symm (f x)) (Q.action h (f x) (Q.action g x w)) =
      mfderiv I(3) I(3) f.symm (f x) (Q.q (f x) (Q.action g x w)) :=
    Q.action_apply h _ _
  have hg : Q.q (f x) (Q.action g x w) = mfderiv I(3) I(3) f x (Q.q x w) :=
    Q.action_apply g _ _
  have hi : mfderiv I(3) I(3) f.symm (f x) (mfderiv I(3) I(3) f x (Q.q x w)) = Q.q x w :=
    InvariantTangentLine.left_derivative (T := f.toEquiv) g.holder.1 g.holder_symm.1 x _
  rw [hg, hi, f.symm_apply_apply] at he
  exact (Q.q x).injective he

theorem reverse_close (A : W ≃L[ℝ] W) (η : ℝ) (hη : 0 < η) :
    ∃ ε > (0:ℝ), ∀ (f : M ≃ₘ^2⟮I(3), I(3)⟯ M),
      (∀ x, ‖(Q.action (C1PlusHolderDiffeo.ofContMDiffTwo f) x).toContinuousLinearMap -
        A.toContinuousLinearMap‖ < ε) →
      ∀ x, ‖(Q.action (C1PlusHolderDiffeo.ofContMDiffTwo f.symm) x).toContinuousLinearMap -
        A.symm.toContinuousLinearMap‖ < η := by
  let : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
  have hc : ContinuousAt ContinuousLinearMap.inverse A.toContinuousLinearMap := by
    rw [← ContinuousLinearMap.ringInverse_eq_inverse]
    exact NormedRing.inverse_continuousAt A.toUnit
  obtain ⟨ε, hε, he⟩ := Metric.continuousAt_iff.mp hc η hη
  refine ⟨ε, hε, ?_⟩
  intro f hf x
  obtain ⟨y, rfl⟩ := f.surjective x
  change ‖(Q.action (C1PlusHolderDiffeo.ofContMDiffTwo f.symm) (f y)).toContinuousLinearMap -
    A.symm.toContinuousLinearMap‖ < η
  rw [reverse_action Q f y]
  have h := he (x := (Q.action (C1PlusHolderDiffeo.ofContMDiffTwo f) y).toContinuousLinearMap)
    (by rw [dist_eq_norm]; exact hf y)
  rwa [ContinuousLinearMap.inverse_equiv, ContinuousLinearMap.inverse_equiv, dist_eq_norm] at h

end
end LedrappierYoung.Vertical.ProjectiveModel
