module

public import Billiards.Grid
public import Billiards.Precision

/-!
# A uniform algorithm for derivatives from sampled values

A single computable binary majorant for all derivatives supplies both
the grid spacing and the modulus to be used when the real argument is
itself presented by dyadic approximations.
-/

@[expose] public section
namespace Billiards.Effective
open scoped ContDiff

abbrev Samples := Number × ℕ → Number
abbrev Queries := ℕ × Number × ℕ

def estimate (S : Samples) (b : ℕ → ℕ) (z : Queries) : Number :=
  let k := z.1
  let n := z.2.2 + 1
  let m := b k + k + n
  let g i := S (point z.2.1 m i,(m+1)*k+n)
  (row m (k+1) k g).getI 0

theorem estimate_comp {S : Samples} (hc : Computable S)
    {b : ℕ → ℕ} (hb : Computable b) : Computable (estimate S b) := by
  let n (z : Queries) := z.2.2+1
  let m (z : Queries) := b z.1 + z.1 + n z
  have hn : Computable n :=
    Computable.succ.comp (Computable.snd.comp Computable.snd)
  have hm : Computable m :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp (hb.comp Computable.fst) Computable.fst) hn
  have hp : Computable (fun z : Queries ↦ (m z+1)*z.1 + n z) :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.succ.comp hm) Computable.fst) hn
  let g (z : Queries) (i : ℕ) := S (point z.2.1 (m z) i,(m z+1)*z.1 + n z)
  have hg : Computable₂ g :=
    (hc.comp ((point_comp (Computable.fst.comp (Computable.snd.comp Computable.fst))
      (hm.comp Computable.fst) Computable.snd).pair (hp.comp Computable.fst))).to₂
  exact get_comp (row_comp hm (Computable.succ.comp Computable.fst) Computable.fst hg)
    (Computable.const 0)

theorem estimate_error {S : Samples} {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hs : ∀ x n, ‖real (S (x,n)) - f (real x)‖ ≤ step n)
    {b : ℕ → ℕ} (hb : ∀ k t, ‖iteratedDeriv (k+1) f t‖ ≤ 2^(b k))
    (x : Number) (k n : ℕ) :
    ‖real (estimate S b (k,x,n)) - iteratedDeriv k f (real x)‖ ≤ step n := by
  let m := b k + k + (n+1)
  let l := (m+1)*k + (n+1)
  let g (i : ℕ) := S (point x m i,l)
  have he (i : ℕ) (_ : i < k+1) :
      ‖real (g i) - f (real x + i * step m)‖ ≤ step l := by
    rw [← real_point]
    exact hs _ _
  have h₁ := row_error m g f (real x) (step l) he k 0 (by omega)
  rw [Nat.cast_zero,zero_mul,add_zero,show (2 / step m)^k * step l = step (n+1) from
    loss m k (n+1)] at h₁
  have h₂ := (bias (step_pos m) hf k (hb k) (real x)).trans (bias_budget (b k) k (n+1))
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add h₁ h₂).trans_eq (half_step n))

end Billiards.Effective
