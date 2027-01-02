/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Linarith

/-!
# An injective derivative at a point of openness

Postcompose with a linear left inverse of the derivative. The resulting
map has identity derivative and an isolated fiber at zero. Openness of
the original map then forces the linear left inverse to have zero kernel.
-/

@[expose] public section

open Filter Function Topology

namespace SmoothDynamics.RankOne.Coarse

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- Openness at the origin rules out positive codimension, even if
differentiability is known only at the origin. -/
theorem surjective_of_open_derivative {f : E → W} {L : E →L[ℝ] W}
    (hf : HasFDerivAt f L 0) (hi : Injective L)
    (ho : ∀ s ∈ 𝓝 (0 : E), f '' s ∈ 𝓝 (f 0)) : Surjective L := by
  obtain ⟨R, hR⟩ := L.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  let T : W →L[ℝ] E := LinearMap.toContinuousLinearMap R
  have ht (v : E) : T (L v) = v := DFunLike.congr_fun hR v
  have hd : HasFDerivAt (T ∘ f) (ContinuousLinearMap.id ℝ E) 0 :=
    (T.hasFDerivAt.comp 0 hf).congr_fderiv (ContinuousLinearMap.ext ht)
  have hs : {x | T (f x) = T (f 0) → x = 0} ∈ 𝓝 (0 : E) := by
    filter_upwards [hd.isLittleO.bound (one_half_pos : (0 : ℝ) < 1 / 2)] with x hx
    intro he
    change ‖T (f x) - T (f 0) - (x - 0)‖ ≤ 1 / 2 * ‖x - 0‖ at hx
    rw [he, sub_self, zero_sub, norm_neg, sub_zero] at hx
    exact norm_eq_zero.mp (le_antisymm (by linarith only [hx]) (norm_nonneg x))
  have hker (u : W) (hu : T u = 0) : u = 0 := by
    have hc : Continuous (fun t : ℝ ↦ f 0 + t • u) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hlim : Tendsto (fun t : ℝ ↦ f 0 + t • u) (𝓝 0) (𝓝 (f 0)) := by
      simpa only [zero_smul, add_zero] using hc.tendsto 0
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
        f 0 + t • u ∈ f '' {x | T (f x) = T (f 0) → x = 0} :=
      (hlim.mono_left nhdsWithin_le_nhds).eventually (ho _ hs)
    have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    obtain ⟨t, hpos, x, hx, he⟩ := (hp.and hev).exists
    have hx₀ : x = 0 := hx (by rw [he, map_add, map_smul, hu, smul_zero, add_zero])
    rw [hx₀] at he
    have hz : t • u = 0 := add_left_cancel (he.symm.trans (add_zero (f 0)).symm)
    exact (smul_eq_zero.mp hz).resolve_left hpos.ne'
  intro y
  refine ⟨T y, sub_eq_zero.mp (hker (L (T y) - y) ?_)⟩
  rw [map_sub, ht, sub_self]

end SmoothDynamics.RankOne.Coarse
