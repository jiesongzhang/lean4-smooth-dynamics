/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.Deformation
public import SmoothDynamics.RankOne.NeutralOrbit
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-!
# Recovery of a continuous displacement for a locally free action

For a smooth finite-dimensional vector action, an isolated stabilizer
at a point suffices to recover the displacement near that point. In
coordinates we first differentiate the orbit curve. Its injective
derivative gives a local left inverse of the graph of the action,
allowing the starting point to vary. Recentering at the value of the
displacement then proves smoothness of the parameter itself.
-/

@[expose] public section

open Function Filter Manifold
open scoped ContDiff Topology

namespace SmoothDynamics.RankOne

variable {V E : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem recover_parameter [FiniteDimensional ℝ V] [FiniteDimensional ℝ E]
    {F : V × E → E} {y : E} (hf : ContDiffAt ℝ ∞ F (0, y))
    (hi : Injective (fderiv ℝ (fun v => F (v, y)) 0)) :
    ∃ k : E × E → V, ContDiffAt ℝ ∞ k (y, F (0, y)) ∧
      ∀ᶠ p : V × E in 𝓝 (0, y), k (p.2, F p) = p.1 := by
  let G : V × E → E × E := fun p => (p.2, F p)
  have hG : ContDiffAt ℝ ∞ G (0, y) := contDiffAt_snd.prodMk hf
  have hF := (hf.differentiableAt (by simp)).hasFDerivAt
  have hd := (hasFDerivAt_snd (𝕜 := ℝ)).prodMk hF
  have hinj : Injective (fderiv ℝ G (0, y)) := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨v, w⟩ h
    change fderiv ℝ (fun p : V × E => (p.2, F p)) (0, y) (v, w) = 0 at h
    rw [hd.fderiv] at h
    have hw : w = 0 := congrArg Prod.fst h
    subst w
    have hv : fderiv ℝ (fun v => F (v, y)) 0 v = 0 := by
      have he := hF.comp (0 : V) (hasFDerivAt_prodMk_left (𝕜 := ℝ) (0 : V) y)
      rw [show fderiv ℝ (fun v => F (v, y)) 0 = _ from he.fderiv]
      exact congrArg Prod.snd h
    exact Prod.ext (hi (hv.trans (map_zero _).symm)) rfl
  obtain ⟨L, hL⟩ := (fderiv ℝ G (0, y)).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hinj)
  have hl : LeftInverse L.toContinuousLinearMap (fderiv ℝ G (0, y)) :=
    fun v => DFunLike.congr_fun hL v
  obtain ⟨K, hk, _, he⟩ := exists_local_leftInverse (by simp : (∞ : ℕ∞ω) ≠ 0)
    hG (hG.differentiableAt (by simp)).hasFDerivAt hl
  exact ⟨Prod.fst ∘ K, hk.fst, he.mono fun _ h => congrArg Prod.fst h⟩

variable {X H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace X] [ChartedSpace H X] [I.Boundaryless] [IsManifold I ∞ X]
    [AddAction V X] [ContMDiffVAdd 𝓘(ℝ, V) I ∞ V X]

private theorem orbit_injective_in_chart (I : ModelWithCorners ℝ E H)
    [I.Boundaryless] [IsManifold I ∞ X] [ContMDiffVAdd 𝓘(ℝ, V) I ∞ V X]
    {x : X} (hfree : ∀ᶠ v : V in 𝓝 0, v +ᵥ x = x → v = 0) :
    Injective (fderiv ℝ (fun v : V => extChartAt I x (v +ᵥ x)) 0) := by
  classical
  let c := extChartAt I x
  have hx : c.symm (c x) = x := extChartAt_to_inv x
  have hu : ContMDiff 𝓘(ℝ, V) I ∞ (fun v : V => v +ᵥ x) :=
    contMDiff_id.vadd contMDiff_const
  have ho : ContDiffAt ℝ ∞ (fun v : V => c (v +ᵥ x)) 0 := by
    apply contMDiffAt_iff_contDiffAt.mp
    apply ContMDiffAt.comp _ _ (hu 0)
    rw [zero_vadd]
    exact contMDiffAt_extChartAt
  have hc : ContMDiffAt 𝓘(ℝ, E) I ∞ c.symm (c x) :=
    (contMDiffOn_extChartAt_symm x).contMDiffAt (extChartAt_target_mem_nhds x)
  let T (u : V) (y : E) := if u +ᵥ x ∈ c.source then c (u +ᵥ c.symm y) else y
  have hnear : ∀ᶠ v : V in 𝓝 0, v +ᵥ x ∈ c.source := by
    have h : c.source ∈ 𝓝 ((0 : V) +ᵥ x) := by rw [zero_vadd]; exact extChartAt_source_mem_nhds x
    exact (hu.continuous.tendsto 0).eventually h
  apply injective_orbit_derivative (ho.differentiableAt (by simp)) _ T
  · intro u
    rw [zero_vadd]
    by_cases h : u +ᵥ x ∈ c.source
    · have hv : ContMDiffAt 𝓘(ℝ, E) I ∞ (fun z => u +ᵥ c.symm z) (c x) :=
        (contMDiffAt_const (I' := 𝓘(ℝ, V))).vadd hc
      have h' : ContMDiffAt I 𝓘(ℝ, E) ∞ c (u +ᵥ c.symm (c x)) := by
        rw [hx]
        exact contMDiffAt_extChartAt' (I := I) (x := x) (by simpa [c] using h)
      simpa only [T, h, ite_true, comp_def] using
        (contMDiffAt_iff_contDiffAt.mp
          (h'.comp (f := fun z => u +ᵥ c.symm z) (c x) hv)).differentiableAt (by simp)
    · simp only [T, h, ite_false]
      exact differentiableAt_id
  · intro v
    have ht : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 0) := by
      have h : Continuous (fun t : ℝ => t • v) := continuous_id.smul continuous_const
      simpa only [zero_smul] using h.tendsto 0
    filter_upwards [ht.eventually hnear] with t ht'
    filter_upwards [ht.eventually hnear] with s hs
    unfold T
    rw [ite_eq_left ht', c.left_inv hs, add_smul, vadd_vadd]
  · filter_upwards [hnear, hfree] with v hv h
    intro he
    rw [zero_vadd] at he
    exact h (c.injOn hv (mem_extChartAt_source x) he)

/-- Smoothness of a continuous translation parameter follows from
smoothness of the translated point for locally free vector actions. -/
theorem smooth_displacement_of_locally_free [FiniteDimensional ℝ V] [FiniteDimensional ℝ E]
    (hfree : ∀ x : X, ∀ᶠ v : V in 𝓝 0, v +ᵥ x = x → v = 0)
    {u : X → V} (hu : Continuous u) (h : ContMDiff I I ∞ (fun x => u x +ᵥ x)) :
    ContMDiff I 𝓘(ℝ, V) ∞ u := by
  intro x
  let c := extChartAt I x
  have hx : c.symm (c x) = x := extChartAt_to_inv x
  have hc : ContMDiffAt I 𝓘(ℝ, E) ∞ c x := contMDiffAt_extChartAt
  have hci : ContMDiffAt 𝓘(ℝ, E) I ∞ c.symm (c x) :=
    (contMDiffOn_extChartAt_symm x).contMDiffAt (extChartAt_target_mem_nhds x)
  let F (p : V × E) := c (p.1 +ᵥ c.symm p.2)
  have hf : ContDiffAt ℝ ∞ F (0, c x) := by
    have h₁ : ContMDiffAt 𝓘(ℝ, V × E) 𝓘(ℝ, V) ∞ Prod.fst ((0 : V), c x) :=
      contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst
    have h₂ : ContMDiffAt 𝓘(ℝ, V × E) 𝓘(ℝ, E) ∞ Prod.snd ((0 : V), c x) :=
      contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd
    have hg : ContMDiffAt 𝓘(ℝ, V × E) I ∞ (fun p : V × E => p.1 +ᵥ c.symm p.2) (0, c x) :=
      h₁.vadd (hci.comp (f := Prod.snd) _ h₂)
    apply contMDiffAt_iff_contDiffAt.mp
    apply ContMDiffAt.comp _ _ hg
    dsimp only
    rwa [hx, zero_vadd]
  have hi : Injective (fderiv ℝ (fun v => F (v, c x)) 0) := by
    simp only [F, hx]
    exact orbit_injective_in_chart I (hfree x)
  obtain ⟨k, hk, hleft⟩ := recover_parameter hf hi
  have hz : F (0, c x) = c x := by simp [F, hx]
  rw [hz] at hk
  let w (z : X) := u z - u x
  have hw : Continuous w := hu.sub continuous_const
  have hwx : w x = 0 := sub_self _
  let f (z : X) := w z +ᵥ z
  have hfx : f x = x := by simp only [f, hwx, zero_vadd]
  have hsm : ContMDiff I I ∞ f := by
    have he : f = fun z => (-u x) +ᵥ (u z +ᵥ z) := by
      funext z
      rw [vadd_vadd, add_comm, ← sub_eq_add_neg]
    rw [he]
    exact (contMDiff_const (I' := 𝓘(ℝ, V))).vadd h
  have he : ContMDiffAt I 𝓘(ℝ, E) ∞ (c ∘ f) x := by
    apply ContMDiffAt.comp _ _ (hsm x)
    rwa [hfx]
  have hg : ContMDiffAt I 𝓘(ℝ, E × E) ∞ (fun z => (c z, c (f z))) x := hc.prodMk_space he
  have hkw : ContMDiffAt I 𝓘(ℝ, V) ∞ w x := by
    have hk' : ContMDiffAt 𝓘(ℝ, E × E) 𝓘(ℝ, V) ∞ k (c x, c (f x)) := by
      rw [hfx]
      exact contMDiffAt_iff_contDiffAt.mpr hk
    apply (hk'.comp (f := fun z => (c z, c (f z))) x hg).congr_of_eventuallyEq
    have ht : Tendsto (fun z => (w z, c z)) (𝓝 x) (𝓝 (0, c x)) := by
      simpa only [hwx] using (hw.continuousAt.prodMk_nhds hc.continuousAt)
    filter_upwards [ht.eventually hleft, extChartAt_source_mem_nhds (I := I) x] with z hl hzc
    change k (c z, c (w z +ᵥ c.symm (c z))) = w z at hl
    rw [c.left_inv hzc] at hl
    exact hl.symm
  have happ : ContMDiffAt I 𝓘(ℝ, V) ∞ (fun z => w z + u x) x :=
    hkw.add contMDiffAt_const
  simpa only [w, sub_add_cancel] using happ

end SmoothDynamics.RankOne
