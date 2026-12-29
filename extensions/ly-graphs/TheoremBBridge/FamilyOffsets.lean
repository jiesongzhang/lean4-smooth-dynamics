import TheoremBBridge.FamilyBijection

/-!
# Vertical offsets along the series lift

The full affine fiber above a point of the expanding line is parametrized
by a displacement from the series lift. In backward time its components
contract independently at their own rates.
-/

open Set Filter Topology Real Manifold
open scoped ContDiff Manifold
open InvariantGraphs InvariantGraphs.ExampleCat InvariantGraphs.ExampleProjective
open InvariantGraphs.ExampleVertical
open LedrappierYoung.CatModel

namespace LedrappierYoung.Fourier
noncomputable section

variable {a b c τ : ℝ}

def point (d : Data) (i : Bool) (c : ℝ) (x : X) (t : ℝ) (w : V) : X × Plane :=
  (orbit d.v t x,embed (axis i (value d c x + translation d c x t) + w))

@[simp] theorem point_zero (d : Data) (i : Bool) (c : ℝ) (x : X) (t : ℝ) :
    point d i c x t 0 = translated d i c x t := by simp [point,translated]

def contraction (a b : ℝ) (n : ℕ) (w : V) : V :=
  (a⁻¹ ^ n * w.1,b⁻¹ ^ n * w.2)

theorem past_shift (d : Data) (ha : 1 < a) (hb : 1 < b) (i : Bool)
    {x y : X} {v u : V} (h : extension d ha hb i (x, embed v) = (y, embed u)) (w : V) :
    extension d ha hb i (x,embed (v + (a⁻¹ * w.1,b⁻¹ * w.2))) = (y,embed (u + w)) := by
  unfold extension at h ⊢
  rw [skew_embed,Prod.mk.injEq] at h
  rw [skew_embed,h.1]
  have he := congrArg coords h.2
  rw [coords_embed,coords_embed] at he
  rw [← he]
  congr 2
  ext <;> simp [step,mul_add,mul_inv_cancel_left₀ (zero_lt_one.trans ha).ne',
    mul_inv_cancel_left₀ (zero_lt_one.trans hb).ne'] <;> ring

theorem point_past (d : Data) (ha : 1 < a) (hb : 1 < b) (i : Bool)
    (hl : (if i then b else a) < d.l) (x : X) (t : ℝ) (w : V) (n : ℕ) :
    let c := if i then b else a
    (extension d ha hb i).symm^[n] (point d i c x t w) =
      point d i c ((base d.A).symm^[n] x) (d.l⁻¹ ^ n * t) (contraction a b n w) := by
  dsimp only
  induction n with
  | zero => simp [contraction]
  | succ n ih =>
    let F := extension d ha hb i
    let c := if i then b else a
    have h : F (translated d i c ((base d.A).symm^[n+1] x) (d.l⁻¹ ^ (n+1) * t)) =
        translated d i c ((base d.A).symm^[n] x) (d.l⁻¹ ^ n * t) := by
      rw [← translated_past d ha hb i hl,← translated_past d ha hb i hl,
        Function.iterate_succ_apply',Homeomorph.apply_symm_apply]
    rw [Function.iterate_succ_apply',ih]
    apply F.injective
    rw [Homeomorph.apply_symm_apply]
    have he := past_shift d ha hb i h (contraction a b n w)
    simpa only [point,contraction,pow_succ',mul_assoc] using he.symm

end
end LedrappierYoung.Fourier
