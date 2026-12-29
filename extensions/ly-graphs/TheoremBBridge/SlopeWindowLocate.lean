import TheoremBBridge.SlopeWindowBasis

/-!
# Locating a continuous invariant line in a dominant cone

Absolute coordinate functions are continuous on the unoriented line.
A single winning coordinate then bounds all representatives of the
line, making its coordinate functional everywhere transverse.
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

noncomputable def inBasis (f : C1PlusHolderDiffeo I(3) M α) (x : M) :
    Coeff →L[ℝ] Coeff :=
  conjugate b (Q.action f x).toContinuousLinearMap

theorem inBasis_apply (x : M) (p : Coeff) :
    b (Q.inBasis b f x p) = Q.action f x (b p) := b.apply_symm_apply _

omit [FiniteDimensional ℝ W] in
private theorem abs_continuous (h : InvariantTangentLine 3 f C)
    {u : M → W} (hu : ∀ x, ‖u x‖ = 1) (hm : ∀ x, Q.q x (u x) ∈ C x)
    (i : Fin 3) : Continuous fun x => |b.symm (u x) i| := by
  let z : W →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp b.symm.toContinuousLinearMap
  have hd (x y : M) : dist |b.symm (u y) i| |b.symm (u x) i| ≤
      ‖z‖ * dist (Q.observation h y) (Q.observation h x) := by
    rw [Real.dist_eq,(Q.observation_eq_iff h x _).mpr ⟨hu x,hm x⟩,
      (Q.observation_eq_iff h y _).mpr ⟨hu y,hm y⟩]
    have hh := antipodes_norm_le z (u y) (u x)
    rw [Real.norm_eq_abs,Real.norm_eq_abs] at hh
    exact hh
  rw [continuous_iff_continuousAt]
  intro x
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hlim := (tendsto_iff_dist_tendsto_zero.mp
    ((Q.continuous_observation h).tendsto x)).const_mul ‖z‖
  rw [mul_zero] at hlim
  exact squeeze_zero (fun _ => dist_nonneg) (hd x) hlim

theorem preserves (h : InvariantTangentLine 3 f C) (x : M)
    {v w : Coeff} (hv : Q.q x (b v) ∈ C x)
    (hw : Q.q (f x) (b w) ∈ C (f x)) (hn : w ≠ 0) :
    ∃ a : ℝ, Q.inBasis b f x v = a • w := by
  have hh := h.invariant x _ hv
  have hp := (Q.q (f x)).map_ne_zero_iff.mpr (b.map_ne_zero_iff.mpr hn)
  rw [h.span hw hp,← Q.action_apply,← Q.inBasis_apply b] at hh
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hh
  rw [← map_smul,← map_smul] at ha
  exact ⟨a,(b.injective ((Q.q _).injective ha)).symm⟩

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsProbabilityMeasure μ]
    [μ.IsOpenPosMeasure]

theorem locate (H : Narrow (Q.inBasis b f) r δ γ)
    (he : Ergodic f μ) (h : InvariantTangentLine 3 f C) :
    ∃ j, ∀ x v, Q.q x (b v) ∈ C x → ‖v‖ = |v j| := by
  choose u hu hm using Q.exists_unit h
  let v := fun x => b.symm (u x)
  have hv (x : M) : Q.q x (b (v x)) ∈ C x := by
    rw [show b (v x) = u x from b.apply_symm_apply _]
    exact hm x
  have hn (x : M) : v x ≠ 0 :=
    b.symm.map_ne_zero_iff.mpr (norm_ne_zero_iff.mp ((hu x).trans_ne one_ne_zero))
  have ht (x : M) (j : Fin 3) (hj : ∀ i, |v x i| ≤ |v x j|) (i : Fin 3) (hi : i < j) :
      |v (f x) i| < |v (f x) j| := by
    obtain ⟨a,ha⟩ := Q.preserves b h x (hv x) (hv _) (hn _)
    have hh := H.strict x (hn _) hj hi
    rw [ha,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,abs_mul,abs_mul] at hh
    exact lt_of_mul_lt_mul_left hh (abs_nonneg _)
  obtain ⟨j,hj⟩ := winner he (fun x i => |v x i|) (Q.abs_continuous b h hu hm) ht
  refine ⟨j,?_⟩
  intro x w hw
  have hne := (Q.q x).map_ne_zero_iff.mpr (b.map_ne_zero_iff.mpr (hn x))
  rw [h.span (hv x) hne] at hw
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hw
  rw [← map_smul,← map_smul] at ha
  have ha' := b.injective ((Q.q x).injective ha)
  rw [← ha',norm_smul,max_eq (v x) (hj x),Pi.smul_apply,smul_eq_mul,abs_mul,Real.norm_eq_abs]

end SmoothFrame
end LedrappierYoung.StrongArc
