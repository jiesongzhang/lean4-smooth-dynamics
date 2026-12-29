import TheoremBBridge.SlopeWindowLocate

/-!
# Normalized invariant graphs and their true projective distance

The dominant coordinate fixes a nonvanishing height. Its positive
unit section yields a continuous graph with that coordinate equal to one.
-/

open MeasureTheory Manifold Bundle Filter Set
open RenormalisationCLT.Pesin
open scoped Topology ContDiff

namespace LedrappierYoung.StrongArc

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "TX(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

variable {M : Type} [MetricSpace M] [ChartedSpace E(3) M] [IsManifold I(3) ∞ M]
    [RiemannianBundle TX(3,M)]
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

namespace SmoothFrame

variable (Q : SmoothFrame 3 M W) {α : ℝ}
    {L : Fin 3 → ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}
open Cone LedrappierYoung.Vertical

variable (b : Coeff ≃L[ℝ] W) {f : C1PlusHolderDiffeo I(3) M α}
    {C : ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}
    {r : Fin 3 → ℝ} {δ γ : ℝ}

theorem normalize {j : Fin 3} (h : InvariantTangentLine 3 f C)
    (hj : ∀ x v, Q.q x (b v) ∈ C x → ‖v‖ = |v j|) :
    ∃ p, Cone.Line f.toHomeomorph.toEquiv (Q.inBasis b f) j p ∧
      ∀ x, Q.q x (b (p x)) ∈ C x := by
  let z : W →L[ℝ] ℝ := (ContinuousLinearMap.proj j).comp b.symm.toContinuousLinearMap
  have hz : Transverse Q C z := by
    intro x w hw hn
    have hp := hn
    have hm : Q.q x (b (b.symm w)) ∈ C x := by rwa [b.apply_symm_apply]
    exact abs_pos.mp ((norm_pos_iff.mpr (b.symm.map_ne_zero_iff.mpr hp)).trans_eq (hj x _ hm))
  let u := hz.unit h
  let p := fun x => (z (u x))⁻¹ • b.symm (u x)
  have ht (x : M) : z (u x) ≠ 0 := (hz.unit_spec h x).2.2.ne'
  have hp (x : M) : p x j = 1 := inv_mul_cancel₀ (ht x)
  have hm (x : M) : Q.q x (b (p x)) ∈ C x := by
    unfold p
    rw [map_smul,map_smul,b.apply_symm_apply]
    exact (C x).smul_mem _ (hz.unit_spec h x).2.1
  have hn (x : M) : ‖p x‖ = 1 := by rw [hj x _ (hm x),hp,abs_one]
  refine ⟨p,⟨?_,hn,hp,?_⟩,hm⟩
  · have hu : Continuous u := hz.continuous h
    exact ((z.continuous.comp hu).inv₀ ht).smul (b.symm.continuous.comp hu)
  intro x
  obtain ⟨a,ha⟩ := Q.preserves b h x (hm x) (hm _)
    (norm_ne_zero_iff.mp ((hn _).trans_ne one_ne_zero))
  rw [ha,Pi.smul_apply,hp,smul_eq_mul,mul_one]
  rfl

variable [CompactSpace M]

theorem near_column (H : Narrow (Q.inBasis b f) r δ γ)
    {j : Fin 3} {p : M → Coeff} (he : ‖column b j‖ = 1)
    (h : InvariantTangentLine 3 f C)
    (P : Cone.Line f.toHomeomorph.toEquiv (Q.inBasis b f) j p)
    (hm : ∀ x, Q.q x (b (p x)) ∈ C x) (x : M) :
    dist (Q.observation h x) (antipodes (column b j)) ≤
      2 * (‖b.toContinuousLinearMap‖ * (2 * δ / γ)) := by
  let u := b (p x)
  have hn : u ≠ 0 := b.map_ne_zero_iff.mpr (norm_ne_zero_iff.mp ((P.norm x).trans_ne one_ne_zero))
  let v := ‖u‖⁻¹ • u
  have hv : ‖v‖ = 1 := by
    rw [show v = ‖u‖⁻¹ • u from rfl,norm_smul,Real.norm_eq_abs,abs_inv,
      abs_of_nonneg (norm_nonneg _),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
  have ht : Q.q x v ∈ C x := by
    unfold v
    rw [map_smul]
    exact (C x).smul_mem _ (hm x)
  rw [(Q.observation_eq_iff h x v).mpr ⟨hv,ht⟩,dist_antipodes]
  refine (chord_le _ _ hv he ‖u‖).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  rw [show ‖u‖ • v = u by unfold v; rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hn),one_smul],
    norm_sub_rev]
  change ‖b (p x) - b (Pi.single j 1)‖ ≤ _
  rw [← map_sub]
  exact (b.toContinuousLinearMap.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (H.near P x) (norm_nonneg _))

end SmoothFrame
end LedrappierYoung.StrongArc
