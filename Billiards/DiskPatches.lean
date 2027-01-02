module

public import Billiards.Restriction
public import Billiards.Leibniz
public import Billiards.Modulus

/-!
# From two holomorphic error functions to the global smooth sides

One compresses the common parameter disk at the two different widths.
The asymmetric bounds on the solutions survive multiplication by the
cutoff and summation over all branch addresses.
-/

@[expose] public section
noncomputable section
open scoped ContDiff Topology
open Filter
namespace Billiards.Gluing
open Coding Optics

def cost (D : ℝ) (k : ℕ) : ℝ := k.factorial * D * 2^k

def errorAt (I : Beam) (P : ℂ → ℂ) := traceReal (unscale P I.left I.width)

theorem derivative_bound {D : ℝ} {m : ℕ} (I : Beam) (P : ℂ → ℂ)
    (hp : ∀ z, ‖z‖ < 2 → DifferentiableAt ℂ P z)
    (hb : ∀ z, ‖z‖ < 2 → ‖P z‖ ≤ D * I.width / 2^m)
    (k : ℕ) (x : ℝ) (hx : x ∈ I.enlarged) :
    ‖iteratedDeriv k (errorAt I P) x‖ ≤ cost D k * I.width * (I.width ^ k)⁻¹ / 2^m := by
  rw [errorAt,real_iterate _ _ (analytic_unscale P hp I hx),Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans
    ((unscale_estimate hp I.pos hb (distance_left I hx) k).trans ?_)
  rw [div_pow,div_div_eq_mul_div]
  exact le_of_eq (by unfold cost; ring)

variable {ι : Type} {B : ι → Beam} {P : ι → ℂ → ℂ}
  {lo hi D : ℝ} {M : ℕ} {l : ι → ℕ}

structure Placement (B : ι → Beam) (lo hi : ℝ) (l : ι → ℕ) : Prop where
  sep : ∀ ⦃i j⦄, i ≠ j → (B i).Separated (B j)
  bounds : lo ≤ hi
  left : ∀ i, lo ≤ (B i).left
  right : ∀ i, (B i).left + (B i).width ≤ hi
  small : ∀ i, 1 / (2:ℝ)^(l i) ≤ (B i).width

structure OnDisks (B : ι → Beam) (P : ι → ℂ → ℂ) (D : ℝ) (M : ℕ) (l : ι → ℕ) : Prop where
  pos : 0 ≤ D
  hol : ∀ i z, ‖z‖ < 2 → DifferentiableAt ℂ (P i) z
  bound : ∀ i z, ‖z‖ < 2 → ‖P i z‖ ≤ D * (B i).width / 2^(2*(M+(l i)^2))

def insert (B : ι → Beam) (P : ι → ℂ → ℂ) :=
  correction (fun i ↦ patch (B i) (errorAt (B i) (P i)))

namespace OnDisks
variable (h : OnDisks B P D M l) (w : Placement B lo hi l)
include h w

theorem real_bounds : LocalErrors B (fun i ↦ errorAt (B i) (P i)) lo hi M (cost D) l where
  sep := w.sep
  bounds := w.bounds
  left := w.left
  right := w.right
  small := w.small
  nonneg k := by have := h.pos; unfold cost; positivity
  regular i _ hx :=
    (show ContDiffAt ℂ ∞ _ _ from (analytic_unscale _ (h.hol i) _ hx).contDiffAt).real_of_complex
  estimate i := derivative_bound _ _ (h.hol i) (h.bound i)

theorem smooth : ContDiff ℝ ∞ (insert B P) :=
  (h.real_bounds w).patched.smooth_sum

theorem exact_on (i : ι) {x : ℝ} (hx : x ∈ (B i).body) :
    insert B P =ᶠ[𝓝 x] errorAt (B i) (P i) :=
  (h.real_bounds w).matches_on_body i hx

theorem all_derivatives (k : ℕ) (x : ℝ) :
    ‖iteratedDeriv k (insert B P) x‖ ≤ major (patchCost (cost D)) M k * (hi-lo) :=
  (h.real_bounds w).patched.sum_bound k x

theorem flat (k : ℕ) {x : ℝ} (hx : ∀ i, x ∉ (B i).enlarged) :
    iteratedDeriv k (insert B P) x = 0 :=
  (h.real_bounds w).patched.flat k hx

end OnDisks
end Billiards.Gluing
