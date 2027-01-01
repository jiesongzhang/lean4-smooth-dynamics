/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.JacobianCharts
public import SmoothDynamics.RankOne.TensorObstruction

/-!
# From the two-copy identity to a smooth marking

Apply the local Fourier argument to the coordinate form of the inverse
marking. The Jacobian lemma then gives smoothness in the other direction.
The local identity and one-variable bounds must be supplied by the
geometry of the two fixed sections.
-/

@[expose] public section

open Function Filter Set Topology Manifold
open scoped ContDiff Manifold TensorProduct

namespace SmoothDynamics.RankOne

variable {E W M N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [MetricSpace M] [ChartedSpace E M]
    [TopologicalSpace N] [ChartedSpace E N] {ψ : M ≃ₜ N}

/-- The central commutator in the coordinates used in Section 7.3.
The arguments of the second function are written in reverse order. -/
def TwoCopyIdentity (ψ : M ≃ₜ N) (q : (E ⊗[ℝ] E) ≃ₗ[ℝ] W) : Prop :=
  ∀ x : M, ∃ U : Set E, IsOpen U ∧ chartAt E x x ∈ U ∧
    U ⊆ (localRepresentative E ψ x).source ∧ ∃ a b : E → E → W,
      LocalSlices a U ∧ LocalSlices b U ∧ ∀ y ∈ U, ∀ z ∈ U,
        q ((localRepresentative E ψ x y) ⊗ₜ[ℝ] (localRepresentative E ψ x z)) =
          a y z - b z y

variable {q : (E ⊗[ℝ] E) ≃ₗ[ℝ] W}

theorem TwoCopyIdentity.smooth (h : TwoCopyIdentity ψ q) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ψ := by
  let := borel E
  let : BorelSpace E := ⟨rfl⟩
  intro x
  obtain ⟨U, ho, hx, _, a, b, ha, hb, hid⟩ := h x
  have hs := smooth_of_tensor_square q ho ha hb hid
  exact contMDiffAt_iff.mpr ⟨ψ.continuous.continuousAt,
    (hs.contDiffAt (ho.mem_nhds hx)).contDiffWithinAt⟩

/-- If two copies have identical markings and the stated local data,
the inverse marking and the marking are both smooth. -/
theorem TwoCopyIdentity.both_smooth [PreconnectedSpace M] (h : TwoCopyIdentity ψ q)
    {J d : M → ℝ} (hj : RepresentsJacobian E ψ J) (hc : Continuous J)
    (hn : ∀ x, 0 ≤ J x) {g : Equiv.Perm M} {δ D r : ℝ} (hg : LocalProductBounds g δ D r)
    (hp : Dense {x | ∃ m : ℕ, 0 < m ∧ IsPeriodicPt g m x})
    (he : ∀ x, J x = J (g x) * Real.exp (d x))
    {L : ℝ} (hl : 0 ≤ L) (hd : ∀ x y, |d x - d y| ≤ L * dist x y) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ψ ∧ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ψ.symm :=
  ⟨h.smooth, smooth_inverse_of_jacobian h.smooth hj hc hn hg hp he hl hd⟩

end SmoothDynamics.RankOne
