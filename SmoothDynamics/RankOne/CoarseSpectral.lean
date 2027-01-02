/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarseFlag
public import SmoothDynamics.RankOne.SpectralReturn

/-!
# Endpoint deletion from periodic wall returns

The periodic model parameters describe just the current parent.
The jet embedding and the resulting smooth extension live in the full
stable coordinates. The only inverse property used for the parameters
is that each neighborhood of zero covers a neighborhood in the parent.
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped ContDiff

namespace SmoothDynamics.RankOne.Coarse

variable {X E Z : Type*} [MetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] {R : ℕ → X → E → E} {N i : ℕ} {x : X} {d : Set X}

/-- Local parametrization of the parent in the stable coordinates.
There is no regularity assumption on an inverse parametrization. -/
structure Parametrizes (R : ℕ → X → E → E) (i : ℕ) (x : X) (z : Z → E) (π : Z → Z) : Prop where
  cover : ∀ s ∈ 𝓝 (0 : Z), ∀ᶠ w in 𝓝 (0 : E), Tail R i x w → ∃ y ∈ s, z y = w
  endpoint : ∀ᶠ y in 𝓝 (0 : Z), R i x (z y) = z (π y)

omit [MetricSpace X] [NormedSpace ℝ E] in
theorem Parametrizes.of_inverse {z : Z → E} {π : Z → Z} {u : E → Z}
    (hu : ContinuousAt u 0) (h₀ : u 0 = 0)
    (he : ∀ᶠ w in 𝓝 (0 : E), Tail R i x w → z (u w) = w)
    (hπ : ∀ᶠ y in 𝓝 (0 : Z), R i x (z y) = z (π y)) :
    Parametrizes R i x z π := by
  have ht : Tendsto u (𝓝 0) (𝓝 0) := by simpa only [h₀] using hu.tendsto
  refine ⟨fun s hs ↦ ?_, hπ⟩
  filter_upwards [he, ht hs] with w hw hw'
  exact fun h ↦ ⟨u w, hw', hw h⟩

/-- Data at a single periodic center. The model parameter space Z and
all constants can depend on the center and stage. The wall estimates
are on model orbits, with no bounds on jets or inverse charts. -/
structure SpectralWall (R : ℕ → X → E → E) (i : ℕ) (x : X) (Z : Type*)
    [NormedAddCommGroup Z] where
  f : E ≃ₜ E
  smooth : ContDiff ℝ ∞ f
  inverse : ContDiff ℝ ∞ f.symm
  fixed : f 0 = 0
  attracts : ∀ w, Tendsto (fun n ↦ f^[n] w) atTop (𝓝 0)
  spectral : gelfandRadius (fderiv ℝ f 0) < 1
  A : Z → Z
  z : Z → E
  π : Z → Z
  model : Parametrizes R i x z π
  centered : z 0 = 0
  cont : ContinuousAt z 0
  origin : A 0 = 0
  conjugates : Semiconj z A f
  contraction : ∃ B q : ℝ, 0 ≤ B ∧ 0 < q ∧ q < 1 ∧
    ∀ n u v, ‖A^[n] u - A^[n] v‖ ≤ B * q ^ n * ‖u - v‖
  holder : ∃ r L θ : ℝ, 0 < r ∧ 0 ≤ L ∧ 0 < θ ∧ θ ≤ 1 ∧
    ∀ u v, ‖u‖ ≤ r → ‖v‖ ≤ r → ‖z u - z v‖ ≤ L * ‖u - v‖ ^ θ
  projection : ContinuousAt π 0
  projection_zero : π 0 = 0
  D : ℕ → Z ≃ Z
  k : ℕ → E ≃ₜ E
  wall_smooth : ∀ n, ContDiff ℝ ∞ (k n)
  wall_inverse : ∀ n, ContDiff ℝ ∞ (k n).symm
  wall_conj : ∀ n, Semiconj z (D n) (k n)
  commutes : ∀ n, Semiconj (k n) f f
  preserves : ∀ n u, D n (π u) = π (D n u)
  polynomial : ∃ e : ℕ, ∀ u, ∃ M : ℝ, 0 ≤ M ∧ ∀ n,
    ‖D n (π u)‖ + ‖(D n).symm (π u)‖ ≤ M * (1 + (n : ℝ)) ^ e
  fast : ∀ u, ∃ C t : ℝ, 0 ≤ C ∧ 0 ≤ t ∧ t < 1 ∧
    ∀ n, ‖D n u - D n (π u)‖ ≤ C * t ^ n

variable [FiniteDimensional ℝ E]

omit [MetricSpace X] in
theorem SpectralWall.extension (S : SpectralWall R i x Z) : Wall R i x := by
  obtain ⟨B, q, hB, hq, hq', hdec⟩ := S.contraction
  obtain ⟨r, L, θ, hr, hL, ht, ht', hholder⟩ := S.holder
  obtain ⟨e, hpoly⟩ := S.polynomial
  obtain ⟨u, hu, _, he⟩ := exists_wall_extension_of_spectral_return S.f S.smooth S.inverse
    S.fixed S.attracts S.spectral S.A S.z S.centered S.cont S.origin S.conjugates
    hB hq hq' hdec hr hL ht ht' hholder S.π S.projection S.projection_zero
    S.D S.k S.wall_smooth S.wall_inverse S.wall_conj S.commutes S.preserves e hpoly S.fast
  refine ⟨u, hu, ?_⟩
  filter_upwards [S.model.cover _ (he.and S.model.endpoint)] with w hw
  intro h
  obtain ⟨y, hy, rfl⟩ := hw h
  exact hy.1.trans hy.2.symm

/-- Slope splitting from model estimates at the periodic centers and
one fixed uniform contraction of the full stable charts. -/
theorem Endpoints.split_of_spectral (A : Endpoints R N) (hd : Dense d)
    (S : Returns R N d) {V : ℕ → d → Type*} [∀ i x, NormedAddCommGroup (V i x)]
    (h : ∀ i, i < N → ∀ x : d, Nonempty (SpectralWall R i x.val (V i x))) :
    ∃ U, Splitting R N U :=
  A.split hd S fun i hi x ↦ (h i hi x).elim SpectralWall.extension


end SmoothDynamics.RankOne.Coarse
