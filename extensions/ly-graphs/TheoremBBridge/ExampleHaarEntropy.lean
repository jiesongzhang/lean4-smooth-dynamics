import TheoremBBridge.ExampleHaarPartition
import PesinBridge.MeanTransfer

/-!
# Fast entropy of Haar measure in the cat example

On the expanding line the preimage of a refined atom has length
the reciprocal of the expanding eigenvalue times the length of the
atom at the image. The information therefore differs from the logarithm
of this eigenvalue by a measurable coboundary. The transfer argument
requires no integrability of the logarithm of atom length.
-/

open Filter Set MeasureTheory Real
open scoped ENNReal
open SmoothDynamics.ConditionalPlaques SmoothDynamics.ConditionalCylinder
open RenormalisationCLT.Pesin

namespace InvariantGraphs.ExampleCat
noncomputable section

open LeafLength
variable {t : ℝ} {P : MeasurablePartition X}

theorem next_slice (p : FastAtoms haar T t P) (x : X) :
    slice P.index x (atom T P.index x 1) = ENNReal.ofReal lam⁻¹ * len P.index (T x) := by
  have hr : 0 < lam := zero_lt_one.trans one_lt_lam
  have hw : window P.index x (atom T P.index x 1) =
      (lam * ·) ⁻¹' {u : ℝ | P.index (E u (T x)) = P.index (T x)} := by
    ext u
    change (P.index (T (E u x)) = P.index (T x) ∧ P.index (E u x) = P.index x) ↔
      P.index (E (lam*u) (T x)) = P.index (T x)
    rw [← T_E]
    exact ⟨And.left,fun h => ⟨h,SmoothDynamics.ConditionalCylinder.antitone p.increasing x (Nat.zero_le 1) h⟩⟩
  rw [slice_apply _ (measurableSet_atom continuous_T.measurable P.measurable_index x 1),
    hw,Real.volume_preimage_mul_left hr.ne',abs_of_pos (inv_pos.mpr hr),len_eq]

theorem step_formula (ht : 0 < t) (hl : t < log lam) (p : FastAtoms haar T t P) :
    ∀ᵐ x ∂haar, mass haar T P.index x 1 =
      (len P.index x).toReal⁻¹ * (lam⁻¹ * (len P.index (T x)).toReal) := by
  filter_upwards [atom_law ht hl p] with x hx
  unfold mass Measure.real
  rw [hx,normalized_apply,next_slice p,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (zero_lt_one.trans one_lt_lam).le)]

theorem entropy_of_partition (ht : 0 < t) (hl : t < log lam) (p : FastAtoms haar T t P) :
    FiniteStep haar T P.index ∧ stepRate haar T P.index = log lam := by
  let v (x : X) := -log (mass haar T P.index x 1)
  let w (x : X) := -log (len P.index x).toReal
  have hv : Measurable v := (measurable_weight haar P.measurable_index
    (P.measurable_index.comp continuous_T.measurable)).ennreal_toReal.log.neg
  have hw : Measurable w := (measurable_len P.measurable_index).ennreal_toReal.log.neg
  have hp : ∀ᵐ x ∂haar, 0 ≤ v x := .of_forall fun _ =>
    neg_nonneg.mpr (log_nonpos measureReal_nonneg measureReal_le_one)
  have hz : ∀ᵐ x ∂haar, 0 < (len P.index x).toReal :=
    (atom_length ht hl p).mono fun _ h => ENNReal.toReal_pos h.1.ne' h.2
  have h : ∀ᵐ x ∂haar, 0 < mass haar T P.index x 1 ∧ v x - log lam = w (T x) - w x := by
    filter_upwards [hz,ergodic_T.toMeasurePreserving.quasiMeasurePreserving.ae hz,
      step_formula ht hl p] with x hx hy he
    have hr : 0 < lam := zero_lt_one.trans one_lt_lam
    unfold v w
    rw [he,log_mul (inv_pos.mpr hx).ne' (mul_pos (inv_pos.mpr hr) hy).ne',log_inv,
      log_mul (inv_pos.mpr hr).ne' hy.ne',log_inv]
    exact ⟨mul_pos (inv_pos.mpr hx) (mul_pos (inv_pos.mpr hr) hy),by ring⟩
  obtain ⟨hi,he⟩ := mean_transfer ergodic_T.toMeasurePreserving (integrable_const (log lam))
    hv hw hp (h.mono fun _ hx => hx.2)
  exact ⟨⟨h.mono fun _ hx => hx.1,hi⟩,he.trans (by simp)⟩

/-- At every cut between zero and the positive exponent, the intrinsic
fast entropy computed from all increasing subordinate labels is log λ. -/
theorem haar_fast_entropy (ht : 0 < t) (hl : t < log lam) :
    HasFastEntropy haar T t (log lam) := by
  obtain ⟨P,hP⟩ := cat_partition ht hl
  obtain ⟨hfin,hrate⟩ := entropy_of_partition ht hl hP
  rw [← hrate]
  exact (hP.subordinate (ae_of_all _ (tube_fast ht hl))).entropy
    ergodic_T.toMeasurePreserving continuous_T_symm ht hfin

end
end InvariantGraphs.ExampleCat
