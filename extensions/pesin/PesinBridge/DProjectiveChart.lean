module

public import PesinBridge.ExampleProjectiveChart
public import PesinBridge.ExampleSpectrum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The differential of the projective action along three invariant lines

The frames can change at every step. Their columns, ordered stable,
unstable, center in homogeneous coordinates, need not be orthogonal.
The signed expansion factors are indexed in dynamical order (s,c,u).
All fiber iterates act on the actual projective space of the ambient
vector space. The slope calculation extends the diagonal computation
in SWSlopeBundle.lean from the JZM 2612.0001 project.
-/

@[expose] public section

open InvariantGraphs.ExampleVertical InvariantGraphs.ExampleProjective

namespace InvariantGraphs.CenterProjective

noncomputable section

/-- The affine chart of a vector with homogeneous coordinates ((s,u),c)
is given by the two slopes s/c and u/c. -/
def axis : Fin 3 → H
  | 0 => ((1,0),0)
  | 1 => ((0,0),1)
  | 2 => ((0,1),0)

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {A : ℕ → W ≃L[ℝ] W} {e : ℕ → H ≃L[ℝ] W} {d : ℕ → Fin 3 → ℝ}

/-- Along a single orbit, each of the three unit directions is invariant.
No regularity of the frame in the base point is required here. -/
structure InvariantFrame (A : ℕ → W ≃L[ℝ] W) (e : ℕ → H ≃L[ℝ] W)
    (d : ℕ → Fin 3 → ℝ) : Prop where
  unit : ∀ n i, ‖e n (axis i)‖ = 1
  step : ∀ n i, A n (e n (axis i)) = d n i • e (n+1) (axis i)

/-- The actual linear iterate, before projectivization. -/
def forward (A : ℕ → W ≃L[ℝ] W) : ℕ → W ≃L[ℝ] W
  | 0 => ContinuousLinearEquiv.refl ℝ W
  | n+1 => (forward A n).trans (A n)

/-- Signed products, allowing the map to reverse any of the lines. -/
def coeff (d : ℕ → Fin 3 → ℝ) (n : ℕ) (i : Fin 3) : ℝ :=
  ∏ k ∈ Finset.range n, d k i

theorem InvariantFrame.axis_forward (h : InvariantFrame A e d) (n : ℕ) (i : Fin 3) :
    forward A n (e 0 (axis i)) = coeff d n i • e n (axis i) := by
  induction n with
  | zero => simp [forward, coeff]
  | succ n ih =>
    change A n (forward A n (e 0 (axis i))) = _
    rw [ih, map_smul, h.step, smul_smul]
    rw [coeff, coeff, Finset.prod_range_succ]

theorem InvariantFrame.coeff_norm (h : InvariantFrame A e d) (n : ℕ) (i : Fin 3) :
    ‖forward A n (e 0 (axis i))‖ = |coeff d n i| := by
  rw [h.axis_forward, norm_smul, Real.norm_eq_abs, h.unit, mul_one]

theorem InvariantFrame.coeff_ne (h : InvariantFrame A e d) (n : ℕ) (i : Fin 3) :
    coeff d n i ≠ 0 := by
  have hx : e 0 (axis i) ≠ 0 := norm_ne_zero_iff.mp (by rw [h.unit]; exact one_ne_zero)
  have hz : forward A n (e 0 (axis i)) ≠ 0 := (forward A n).map_ne_zero_iff.mpr hx
  intro he
  rw [h.axis_forward, he, zero_smul] at hz
  exact hz rfl

/-- Projectivization of a linear equivalence. -/
def act {U Z : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (L : U ≃L[ℝ] Z) :
    Projectivization ℝ U → Projectivization ℝ Z :=
  Projectivization.map L.toLinearEquiv.toLinearMap L.injective

/-- Act on lines, one step at a time. -/
def projective (A : ℕ → W ≃L[ℝ] W) : ℕ → Projectivization ℝ W → Projectivization ℝ W
  | 0 => id
  | n+1 => act (A n) ∘ projective A n

theorem projective_mk (A : ℕ → W ≃L[ℝ] W) (n : ℕ) (w : W) (hw : w ≠ 0) :
    projective A n (Projectivization.mk ℝ w hw) =
      Projectivization.mk ℝ (forward A n w) ((forward A n).map_ne_zero_iff.mpr hw) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [projective, Function.comp_apply, ih, act, Projectivization.map_mk]
    rfl

/-- The slope v corresponds to the line through the representative (v,1). -/
def line (u : H ≃L[ℝ] W) (v : V) : Projectivization ℝ W :=
  Projectivization.mk ℝ (u (v,1)) (u.map_ne_zero_iff.mpr (affine_ne_zero v))

def slopes (u : H ≃L[ℝ] W) (p : Projectivization ℝ W) : V := coords (act u.symm p)

@[simp] theorem slopes_line (u : H ≃L[ℝ] W) (v : V) : slopes u (line u v) = v := by
  have hh : act u.symm (line u v) = embed v := by
    rw [act, line, Projectivization.map_mk, embed]
    apply (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr
    exact ⟨1, (one_smul ℝ _).trans (u.symm_apply_apply _).symm⟩
  rw [slopes, hh, coords_embed]

/-- The actual projective iterate, read in the moving slope charts. -/
def inChart (A : ℕ → W ≃L[ℝ] W) (e : ℕ → H ≃L[ℝ] W) (n : ℕ) (v : V) : V :=
  slopes (e n) (projective A n (line (e 0) v))

def induced (d : ℕ → Fin 3 → ℝ) (n : ℕ) : V →L[ℝ] V :=
  diagonal (coeff d n 0 / coeff d n 1) (coeff d n 2 / coeff d n 1)

theorem InvariantFrame.vector_forward (h : InvariantFrame A e d) (n : ℕ) (v : V) :
    forward A n (e 0 (v,1)) = coeff d n 1 • e n (induced d n v,1) := by
  have hrep (w : V) : ((w, (1 : ℝ)) : H) =
      w.1 • axis 0 + w.2 • axis 2 + axis 1 := by
    ext <;> simp [axis]
  rw [hrep, hrep (induced d n v)]
  simp only [map_add, map_smul, h.axis_forward, smul_add, smul_smul, induced, diagonal_apply]
  have hn := h.coeff_ne n 1
  rw [← mul_assoc (coeff d n 1), mul_div_cancel₀ _ hn, ← mul_assoc (coeff d n 1),
    mul_div_cancel₀ _ hn, mul_comm v.1, mul_comm v.2]

theorem InvariantFrame.projective_line (h : InvariantFrame A e d) (n : ℕ) (v : V) :
    projective A n (line (e 0) v) = line (e n) (induced d n v) := by
  rw [line, projective_mk, line]
  apply (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr
  exact ⟨coeff d n 1, (h.vector_forward n v).symm⟩

theorem InvariantFrame.center (h : InvariantFrame A e d) (n : ℕ) :
    projective A n (line (e 0) 0) = line (e n) 0 := by
  rw [h.projective_line, map_zero]

theorem InvariantFrame.chart_eq (h : InvariantFrame A e d) (n : ℕ) :
    inChart A e n = ⇑(induced d n) := by
  funext v
  rw [inChart, h.projective_line, slopes_line]

/-- The vertical derivative of the n-th iterate along the center graph. -/
theorem InvariantFrame.derivative (h : InvariantFrame A e d) (n : ℕ) :
    fderiv ℝ (inChart A e n) 0 = induced d n := by
  rw [h.chart_eq, ContinuousLinearMap.fderiv]

end

end InvariantGraphs.CenterProjective
