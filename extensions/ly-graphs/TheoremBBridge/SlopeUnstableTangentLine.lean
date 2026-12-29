import TheoremBBridge.SlopeUnstableData

/-! Recognition of the prescribed strong tangent line inside the cover. -/

open MeasureTheory Manifold Bundle Filter Set
open scoped Topology Manifold ContDiff
open RenormalisationCLT.Pesin

namespace LedrappierYoung.Vertical

noncomputable section
local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "TX(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

open LedrappierYoung.StrongArc LedrappierYoung.StrongArc.Cone
open LedrappierYoung.StrongArc.Cone.Backward

variable {M W : Type} [MetricSpace M] [ChartedSpace E(3) M] [IsManifold I(3) ∞ M]
    [RiemannianBundle TX(3,M)] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {Q : SmoothFrame 3 M W} {z : W →L[ℝ] ℝ}
    {L : ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}

set_option maxHeartbeats 1200000

namespace FlatQuotient

variable [AddCommGroup M] (B : FlatQuotient Q) (b : Coeff ≃L[ℝ] W)
    {ρ a K : ℝ} {F : Coeff ≃ₜ Coeff} {α : ℝ} {f : C1PlusHolderDiffeo I(3) M α}

theorem lifted_field
    {r : Fin 3 → ℝ} {δ γ : ℝ} (H : Bounds (diff F) ρ (r 2) K) (hF : ContDiff ℝ 1 F)
    (hc : ∀ x, B.proj (b (F x)) = f (B.proj (b x)))
    (hd : ∀ x, fderiv ℝ F x = Q.inBasis b f (B.proj (b x)))
    (hgap : ρ + δ < |r 2|) (hn : Narrow (Q.inBasis b f) r δ γ)
    {p : M → Coeff} (P : Cone.Line f.toHomeomorph.toEquiv (Q.inBasis b f) 2 p)
    (hm : ∀ x, Q.q x (b (p x)) ∈ L x) :
    ∀ x, Q.q (B.proj (b x)) (b (field H hF x)) ∈ L (B.proj (b x)) := by
  let pr (x : Coeff) := B.proj (b x)
  let c (x : Coeff) := Q.inBasis b f (pr x) (p (pr x)) 2
  have h₁ (x) : ρ ≤ |c x| := by
    have he := hn.rows (pr x) (p (pr x)) 2
    rw [P.axis,P.norm,mul_one,mul_one] at he
    change |c x - r 2| ≤ δ at he
    linarith only [hgap,(abs_le.mp (abs_delta he)).1]
  have h₂ (x) : fderiv ℝ F x (p (pr x)) = c x • p (pr (F x)) := by
    rw [hd,show pr (F x) = f (pr x) from hc x]
    exact P.eq _
  intro x
  rw [field_eq H hF (p ∘ pr) (fun y => P.norm _) (fun y => P.axis _) c h₁ h₂]
  exact hm _

theorem back_field
    (f : M ≃ₘ^2⟮I(3), I(3)⟯ M) (hL : InvariantTangentLine 3 f L)
    (hu : ∀ x, 1 < lineExpansion 3 f L x)
    (hd : ∀ x, fderiv ℝ F.symm x = Q.inBasis b (C1PlusHolderDiffeo.ofContMDiffTwo f.symm)
      (B.proj (b x))) {p : Coeff → Coeff}
    (hm : ∀ x, Q.q (B.proj (b x)) (b (p x)) ∈ L (B.proj (b x))) :
    ∀ x, ‖b (fderiv ℝ F.symm x (p x))‖ ≤ ‖b (p x)‖ := by
  let g := C1PlusHolderDiffeo.ofContMDiffTwo f.symm
  have hf : ContMDiff I(3) I(3) 1 f.toEquiv := f.contMDiff.of_le (by decide)
  have hi : ContMDiff I(3) I(3) 1 f.toEquiv.symm := f.symm.contMDiff.of_le (by decide)
  have hl : InvariantTangentLine 3 g L := hL.inverse (T := f.toEquiv) hf hi
  have hh (z : M) : lineExpansion 3 g L z ≤ 1 := by
    obtain ⟨y,rfl⟩ := f.toEquiv.surjective z
    exact (hL.expansion_inverse (T := f.toEquiv) hf hi y).trans_le
      (inv_le_one_of_one_le₀ (hu y).le)
  intro x
  rw [hd,Q.inBasis_apply]
  let y := B.proj (b x)
  change ‖Q.action g y (b (p x))‖ ≤ _
  rw [← (Q.q (g y)).norm_map,Q.action_apply,hl.norm_eq _ (hm x),LinearIsometryEquiv.norm_map]
  exact mul_le_of_le_one_left (norm_nonneg _) (hh y)

theorem lift_bounds
    {r : Fin 3 → ℝ} {δ γ : ℝ} (hF : ContDiff ℝ 1 F)
    (hd : ∀ x, fderiv ℝ F x = Q.inBasis b f (B.proj (b x)))
    (hn : Narrow (Q.inBasis b f) r δ γ) (hs : |r 0| < 1) (hc : |r 1| = 1) :
    ∃ ρ K : ℝ, ρ+δ < |r 2| ∧ Bounds (diff F) ρ (r 2) K := by
  refine bounds_of_narrow F hF (γ := γ) ?_ hs.le hc
  refine ⟨hn.pos,hn.error,hn.small,hn.gap,?_⟩
  intro x v i
  rw [hd]
  exact hn.rows _ _ _

end FlatQuotient
end
end LedrappierYoung.Vertical
