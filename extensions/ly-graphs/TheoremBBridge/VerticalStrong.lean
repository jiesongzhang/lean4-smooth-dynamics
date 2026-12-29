import TheoremBBridge.VerticalVelocity

/-!
# Strong traces give the unstable derivative

The inverse parameter of the strong trace has bounded derivative.
The embedded arc itself has unit speed in the given strong line.
-/

open MeasureTheory Manifold Bundle Filter Module Set
open SmoothDynamics.Frame SmoothDynamics.GrowthTransport
open scoped Topology Manifold

namespace LedrappierYoung.Vertical

noncomputable section

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "TX(" d "," N ")" => (fun z : N => TangentSpace I(d) z)


open scoped ContDiff MeasureTheory
open RenormalisationCLT.Pesin InvariantGraphs
open LedrappierYoung.StrongArc

variable {M V : Type} [MetricSpace M] [ChartedSpace E(3) M] [IsManifold I(3) ∞ M]
    [RiemannianBundle TX(3,M)] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {α : ℝ} {f : C1PlusHolderDiffeo I(3) M α}
    {C : ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}
    {Q : SmoothFrame 3 M V} {z : V →L[ℝ] ℝ}
    {U : ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}
    {arc : M → ℝ → M}

local notation "A" => 𝓘(ℝ, ℝ × ℝ)

namespace DiskContraction


section

variable {B : ℝ × ℝ → M} {ρ H t y : ℝ}
    (W : SmoothFrame 3 M V) (D : StrongArcs 3 f arc U)

include D in
theorem vel_origin (x : M) :
    W.q x (vel W (arc x) 0) ∈ U x ∧ ‖vel W (arc x) 0‖ = 1 := by
  have h : |(0:ℝ)| ≤ D.r := by simpa using D.hr.le
  have hmem : W.q (arc x 0) (vel W (arc x) 0) ∈ U (arc x 0) := by
    rw [vel, LinearIsometryEquiv.apply_symm_apply]
    exact D.tangent x 0 h
  rw [D.origin] at hmem
  exact ⟨hmem, ((W.q (arc x 0)).symm.norm_map _).trans (D.speed x 0 h)⟩

include W D in
theorem strong_derivative (S : StrongTrace arc B ρ H t y)
    (hs : ContMDiffAt A I(3) 1 B (t,y)) (hy : y ∈ Ioo (-ρ) ρ) :
    ∃ b : ℝ, |b| ≤ 1/3 ∧ derivative B (t,y) (b,1) ∈ U (B (t,y)) ∧
      ‖derivative B (t,y) (b,1)‖ = |deriv S.signed y| ∧ |deriv S.signed y| ≤ H := by
  obtain ⟨b,hd,hb⟩ := S.tilt _ (Ioo_subset_Icc_self hy)
  obtain ⟨r,hr,hR⟩ := S.speed _ (Ioo_subset_Icc_self hy)
  let γ (s : ℝ) := (S.pos s,s)
  have hγ : HasDerivAt γ (b,1) y := hd.prodMk (hasDerivAt_id y)
  have hp : γ y = (t,y) := Prod.ext S.start rfl
  have he : B ∘ γ =ᶠ[𝓝 y] arc (B (t,y)) ∘ S.signed := by
    filter_upwards [isOpen_Ioo.mem_nhds hy] with s hs using S.eq_arc _ (Ioo_subset_Icc_self hs)
  have hh := (D.smooth (B (t,y)) (S.signed y)
    (by simpa [S.zero] using D.hr.le)).mdifferentiableAt one_ne_zero
  have hv := (vel_disk (Q := W) hs hγ hp).trans ((vel_congr he).trans (vel_comp hr hh))
  rw [S.zero] at hv
  have hd' := (W.q (B (t,y))).symm_apply_eq.mp hv
  have hu := vel_origin W D (B (t,y))
  refine ⟨b,hb,?_,?_,?_⟩
  · rw [hd',map_smul]
    exact (U _).smul_mem _ hu.1
  · rw [hd',LinearIsometryEquiv.norm_map,norm_smul,hu.2,mul_one,hr.deriv,Real.norm_eq_abs]
  · rw [hr.deriv]
    exact hR

end

end DiskContraction
end
end LedrappierYoung.Vertical
