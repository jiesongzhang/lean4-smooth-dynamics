module

public import PesinBridge.ExampleProjective
public import PesinBridge.ExampleSpectrum

/-!
# Skew products on a compact projective fiber

The affine chart is preserved by every fiber map. We compute all
vertical growth rates by differentiating the actual iterates in that
chart. The result holds along every orbit which starts in the affine
chart, in particular along any invariant graph with values there.
-/

@[expose] public section

open Filter Topology
open InvariantGraphs.ExampleVertical

namespace InvariantGraphs.ExampleProjective

noncomputable section

variable {X : Type*} [TopologicalSpace X] {a b : ℝ} {p : X → V}

set_option maxHeartbeats 1200000 in
/-- The inverse uses the translation at the inverse image of the center. -/
def skew (ha : 1 < a) (hb : 1 < b) (T : X ≃ₜ X) {p : X → V} (hp : Continuous p) :
    X × Plane ≃ₜ X × Plane where
  toFun z := (T z.1, action ha hb (p z.1) z.2)
  invFun z := (T.symm z.1, (action ha hb (p (T.symm z.1))).symm z.2)
  left_inv z := by simp
  right_inv z := by simp
  continuous_toFun := by
    have h : Continuous (fun z : X × Plane => (p z.1, z.2)) :=
      (hp.comp continuous_fst).prodMk continuous_snd
    exact (T.continuous.comp continuous_fst).prodMk ((continuous_action ha hb).comp h)
  continuous_invFun := by
    have h : Continuous (fun z : X × Plane => (p (T.symm z.1), z.2)) :=
      (hp.comp (T.symm.continuous.comp continuous_fst)).prodMk continuous_snd
    exact (T.symm.continuous.comp continuous_fst).prodMk ((continuous_action_symm ha hb).comp h)

@[simp] theorem skew_fst (ha : 1 < a) (hb : 1 < b) (T : X ≃ₜ X)
    (hp : Continuous p) (z : X × Plane) :
    (skew ha hb T hp z).1 = T z.1 := rfl

@[simp] theorem skew_embed (ha : 1 < a) (hb : 1 < b) (T : X ≃ₜ X)
    (hp : Continuous p) (x : X) (v : V) :
    skew ha hb T hp (x,embed v) = (T x, embed (step a b (p x) v)) :=
  Prod.ext rfl (action_embed ha hb _ _)

theorem skew_iterate_embed (ha : 1 < a) (hb : 1 < b) (T : X ≃ₜ X)
    (hp : Continuous p) (x : X) (v : V) (n : ℕ) :
    (skew ha hb T hp)^[n] (x, embed v) =
      (T^[n] x, embed (iterate a b (fun j => p (T^[j] x)) n v)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, skew_embed, Function.iterate_succ_apply', iterate,
      Function.comp_apply]

/-- The derivative is taken along the fiber, using the same standard
chart in the source and at the final base point. -/
def fiberRates (F : X × Plane → X × Plane) (x : X) (v : V) : Set ℝ :=
  {r | ∃ w : V, w ≠ 0 ∧ Tendsto (fun n : ℕ =>
    (n : ℝ)⁻¹ * Real.log ‖fderiv ℝ (fun u => coords (F^[n] (x, embed u)).2) v w‖)
      atTop (𝓝 r)}

theorem skew_rates (ha : 1 < a) (hab : a < b) (T : X ≃ₜ X)
    (hp : Continuous p) (x : X) (v : V) :
    fiberRates (skew ha (ha.trans hab) T hp) x v = {Real.log a, Real.log b} := by
  rw [← rates_eq ha hab (fun j => p (T^[j] x)) v]
  simp only [fiberRates, rates, skew_iterate_embed, coords_embed]

end

end InvariantGraphs.ExampleProjective
