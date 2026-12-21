/-
Copyright (c) 2026 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.GrowthTransport
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Derivatives of semiconjugate maps

For a differentiable factor map `p` between normed spaces, the derivative at each
point intertwines the two derivative cocycles. Invertibility of the dynamics
gives equality of the transported vertical spaces. A tempered upper bound for
the derivative of `p` on both half-orbits transports exponent spaces at a common
regular point. Regularity of the two splittings is an explicit hypothesis.
-/

@[expose] public section

open Filter
open scoped NNReal Topology

namespace SmoothDynamics.DerivativeCocycle

open GrowthTransport

variable {E B : Type*} [NormedAddCommGroup E] [NormedAddCommGroup B]
    {f : E → E} {g : B → B} {p : E → B} {F : E ≃ E} {G : B ≃ B}

section ChainRule

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E] [NormedSpace 𝕜 B]

/-- The derivative cocycle, with the first `n` steps acting on the right. -/
theorem fderiv_iterate_add (hf : Differentiable 𝕜 f) (m n : ℕ) (x : E) :
    fderiv 𝕜 f^[m + n] x =
      (fderiv 𝕜 f^[m] (f^[n] x)).comp (fderiv 𝕜 f^[n] x) := by
  rw [Function.iterate_add, fderiv_comp x (hf.iterate m _) (hf.iterate n x)]

/-- Differentiate the semiconjugacy of the iterates at the starting point. -/
theorem fderiv_semiconj (h : Function.Semiconj p f g)
    (hp : Differentiable 𝕜 p) (hf : Differentiable 𝕜 f) (hg : Differentiable 𝕜 g)
    (n : ℕ) (x : E) :
    (fderiv 𝕜 p (f^[n] x)).comp (fderiv 𝕜 f^[n] x) =
      (fderiv 𝕜 g^[n] (p x)).comp (fderiv 𝕜 p x) := by
  rw [← fderiv_comp x (hp _) (hf.iterate n x), (h.iterate_right n).comp_eq,
    fderiv_comp x (hg.iterate n _) (hp x)]

/-- Forward invariance of the vertical spaces also holds for endomorphisms. -/
theorem map_ker_le (h : Function.Semiconj p f g)
    (hp : Differentiable 𝕜 p) (hf : Differentiable 𝕜 f) (hg : Differentiable 𝕜 g)
    (n : ℕ) (x : E) :
    (LinearMap.ker (fderiv 𝕜 p x).toLinearMap).map (fderiv 𝕜 f^[n] x).toLinearMap ≤
      LinearMap.ker (fderiv 𝕜 p (f^[n] x)).toLinearMap := by
  rintro _ ⟨v, hv, rfl⟩
  change fderiv 𝕜 p x v = 0 at hv
  change ((fderiv 𝕜 p (f^[n] x)).comp (fderiv 𝕜 f^[n] x)) v = 0
  rw [fderiv_semiconj h hp hf hg, ContinuousLinearMap.comp_apply, hv, map_zero]

/-- A left inverse for the iterated derivative is obtained by differentiating
the inverse iterate at the endpoint. -/
theorem leftInverse_fderiv_iterate (hF : Differentiable 𝕜 F)
    (hFi : Differentiable 𝕜 F.symm) (n : ℕ) (x : E) :
    Function.LeftInverse (fderiv 𝕜 F.symm^[n] (F^[n] x)) (fderiv 𝕜 F^[n] x) := by
  have hinv : Function.LeftInverse F.symm^[n] F^[n] := F.left_inv.iterate n
  intro v
  change ((fderiv 𝕜 F.symm^[n] (F^[n] x)).comp (fderiv 𝕜 F^[n] x)) v = v
  rw [← fderiv_comp x (hFi.iterate n _) (hF.iterate n x), hinv.id, fderiv_id]
  rfl

/-- For invertible dynamics the derivative maps each vertical space onto the
vertical space at the endpoint, even if the dimension is infinite. -/
theorem map_ker_eq (h : Function.Semiconj p F G) (hp : Differentiable 𝕜 p)
    (hF : Differentiable 𝕜 F) (hFi : Differentiable 𝕜 F.symm)
    (hG : Differentiable 𝕜 G) (hGi : Differentiable 𝕜 G.symm) (n : ℕ) (x : E) :
    (LinearMap.ker (fderiv 𝕜 p x).toLinearMap).map (fderiv 𝕜 F^[n] x).toLinearMap =
      LinearMap.ker (fderiv 𝕜 p (F^[n] x)).toLinearMap := by
  refine le_antisymm (map_ker_le h hp hF hG n x) ?_
  have hi : Function.Semiconj p F.symm G.symm := h.inverses_right F.right_inv G.left_inv
  have hx : F.symm^[n] (F^[n] x) = x := F.left_inv.iterate n x
  intro w hw
  refine ⟨fderiv 𝕜 F.symm^[n] (F^[n] x) w, ?_, ?_⟩
  · have hk := map_ker_le hi hp hFi hGi n (F^[n] x)
    rw [hx] at hk
    exact hk (Submodule.mem_map_of_mem hw)
  · have he := leftInverse_fderiv_iterate hFi hF n (F^[n] x)
    rw [hx] at he
    exact he w

end ChainRule

variable [NormedSpace ℝ E] [NormedSpace ℝ B] {x v : E}

/-- Norm of a tangent vector transported by the derivative of the iterate. -/
noncomputable def normOrbit (f : E → E) (x v : E) (n : ℕ) : ℝ :=
  ‖fderiv ℝ f^[n] x v‖

/-- For a diffeomorphism, a nonzero vector never vanishes along the cocycle.
Only convergence of the normalized logarithms needs to be checked. -/
theorem hasRate_iff (hF : Differentiable ℝ F) (hFi : Differentiable ℝ F.symm)
    (hv : v ≠ 0) (a : ℝ) :
    HasRate (normOrbit F x v) a ↔
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log ‖fderiv ℝ F^[n] x v‖) atTop (𝓝 a) := by
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨Eventually.of_forall fun n ↦ ?_, h⟩⟩
  have hne := (leftInverse_fderiv_iterate hF hFi n x).injective.ne hv
  rw [map_zero] at hne
  exact norm_pos_iff.mpr hne

/-- An upper bound with zero growth rate for the projection derivative on one
half-orbit. The derivative itself may vanish. -/
def TemperedAlong (p : E → B) (f : E → E) (x : E) : Prop :=
  ∃ c : ℕ → ℝ, HasRate c 0 ∧ ∀ᶠ n in atTop, ‖fderiv ℝ p (f^[n] x)‖ ≤ c n

/-- A uniform upper bound suffices, including the degenerate bound zero. -/
theorem TemperedAlong.of_bound {C : ℝ} (h : ∀ n : ℕ, ‖fderiv ℝ p (f^[n] x)‖ ≤ C) :
    TemperedAlong p f x :=
  ⟨_, hasRate_const (a := max 1 C) (lt_max_of_lt_left zero_lt_one),
    Eventually.of_forall fun n ↦ (h n).trans (le_max_right _ _)⟩

/-- A globally Lipschitz factor gives the same bound in either time direction. -/
theorem TemperedAlong.of_lipschitz {C : ℝ≥0} (hp : LipschitzWith C p) :
    TemperedAlong p f x :=
  .of_bound (C := C) fun _ ↦ norm_fderiv_le_of_lipschitz ℝ hp

/-- Compact invariant sets suffice when the projection derivative is continuous there. -/
theorem TemperedAlong.of_compact {K : Set E} (hK : IsCompact K)
    (hp : ContinuousOn (fderiv ℝ p) K) (hf : Set.MapsTo f K K) (hx : x ∈ K) :
    TemperedAlong p f x := by
  obtain ⟨C, hC⟩ := hK.bddAbove_image hp.norm
  exact .of_bound (C := C) fun n ↦ hC ⟨_, hf.iterate n hx, rfl⟩

/-- The growth estimate uses the norm of the projection derivative only at
the endpoint of the orbit segment. -/
theorem normOrbit_le (h : Function.Semiconj p f g)
    (hp : Differentiable ℝ p) (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (x v : E) (n : ℕ) :
    normOrbit g (p x) (fderiv ℝ p x v) n ≤ ‖fderiv ℝ p (f^[n] x)‖ * normOrbit f x v n := by
  change ‖((fderiv ℝ g^[n] (p x)).comp (fderiv ℝ p x)) v‖ ≤ _
  rw [← fderiv_semiconj h hp hf hg]
  exact (fderiv ℝ p (f^[n] x)).le_opNorm (fderiv ℝ f^[n] x v)

/-- The vectorwise growth bound used by `GrowthTransport.map_eq_of_growth`. -/
theorem TemperedAlong.temperedOver (ht : TemperedAlong p f x)
    (h : Function.Semiconj p f g) (hp : Differentiable ℝ p)
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (v : E) :
    TemperedOver (normOrbit g (p x) (fderiv ℝ p x v)) (normOrbit f x v) := by
  obtain ⟨c, hc, hle⟩ := ht
  refine ⟨c, hc, ?_⟩
  filter_upwards [hle] with n hn
  exact (normOrbit_le h hp hf hg x v n).trans
    (mul_le_mul_of_nonneg_right hn (norm_nonneg _))

/-- At a common regular point, a differentiable semiconjugacy with surjective
derivative maps each exponent space onto the corresponding space on the base.
The two growth bounds follow from `TemperedAlong.of_lipschitz` for Lipschitz
factors or `TemperedAlong.of_compact` on a compact invariant set. -/
theorem map_eq_of_growth {U : ℝ → Submodule ℝ E} {V : ℝ → Submodule ℝ B}
    (h : Function.Semiconj p F G) (hp : Differentiable ℝ p)
    (hF : Differentiable ℝ F) (hFi : Differentiable ℝ F.symm)
    (hG : Differentiable ℝ G) (hGi : Differentiable ℝ G.symm)
    (hs : Function.Surjective (fderiv ℝ p x))
    (ht : TemperedAlong p F x) (hti : TemperedAlong p F.symm x)
    (hU : iSup U = ⊤) (hV : iSupIndep V)
    (hu : ∀ i, ∀ v ∈ U i, v ≠ 0 →
      HasRate (normOrbit F x v) i ∧ HasRate (normOrbit F.symm x v) (-i))
    (hv : ∀ w, w ≠ 0 → ∃ r s, HasRate (normOrbit G (p x) w) r ∧
      HasRate (normOrbit G.symm (p x) w) s ∧ ∀ i, r ≤ i → s ≤ -i → w ∈ V i) :
    ∀ i, (U i).map (fderiv ℝ p x).toLinearMap = V i := by
  have hi : Function.Semiconj p F.symm G.symm := h.inverses_right F.right_inv G.left_inv
  exact GrowthTransport.map_eq_of_growth (p := (fderiv ℝ p x).toLinearMap) hs hU hV hu hv
    fun v _ ↦ ⟨ht.temperedOver h hp hF hG v, hti.temperedOver hi hp hFi hGi v⟩

/-- For a skew product, projection to the base has constant derivative. This
version needs no estimates on the projection and no compactness hypotheses. -/
theorem map_eq_of_growth_fst {T : E × B ≃ E × B} {z : E × B}
    {U : ℝ → Submodule ℝ (E × B)} {V : ℝ → Submodule ℝ E}
    (h : Function.Semiconj Prod.fst T F)
    (hT : Differentiable ℝ T) (hTi : Differentiable ℝ T.symm)
    (hF : Differentiable ℝ F) (hFi : Differentiable ℝ F.symm)
    (hU : iSup U = ⊤) (hV : iSupIndep V)
    (hu : ∀ i, ∀ v ∈ U i, v ≠ 0 →
      HasRate (normOrbit T z v) i ∧ HasRate (normOrbit T.symm z v) (-i))
    (hv : ∀ w, w ≠ 0 → ∃ r s, HasRate (normOrbit F z.1 w) r ∧
      HasRate (normOrbit F.symm z.1 w) s ∧ ∀ i, r ≤ i → s ≤ -i → w ∈ V i) :
    ∀ i, (U i).map (LinearMap.fst ℝ E B) = V i := by
  have hd : fderiv ℝ Prod.fst z = ContinuousLinearMap.fst ℝ E B :=
    (ContinuousLinearMap.fst ℝ E B).fderiv
  have hs : Function.Surjective (fderiv ℝ Prod.fst z) := by
    rw [hd]
    exact Prod.fst_surjective
  simpa only [hd, ContinuousLinearMap.coe_fst] using
    map_eq_of_growth h (ContinuousLinearMap.fst ℝ E B).differentiable hT hTi hF hFi hs
      (.of_lipschitz LipschitzWith.prod_fst) (.of_lipschitz LipschitzWith.prod_fst) hU hV hu hv

end SmoothDynamics.DerivativeCocycle
