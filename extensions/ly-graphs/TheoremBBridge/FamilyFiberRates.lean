import TheoremBBridge.FamilyFiberMetric
import PesinBridge.Paper

/-!
# Coordinates left free by each spectral cut

A strict decay threshold at a vertical exponent forces the corresponding
coordinate of the displacement to vanish. The other coordinates need
only satisfy their own tests.
-/

open Set Filter Topology Real Manifold
open scoped ContDiff Manifold
open InvariantGraphs InvariantGraphs.ExampleCat InvariantGraphs.ExampleProjective
open InvariantGraphs.ExampleVertical
open LedrappierYoung.CatModel

namespace LedrappierYoung.Fourier
noncomputable section

variable {a b c τ : ℝ}

def Allowed (a b τ : ℝ) (w : V) : Prop :=
  (log a ≤ τ → w.1 = 0) ∧ (log b ≤ τ → w.2 = 0)

private theorem individual {r : ℝ} (ha : 1 < a) (h : log a ≤ τ → r = 0) :
    ∃ s : ℝ, τ < s ∧ ∀ n : ℕ, a⁻¹ ^ n * |r| ≤ |r| * exp (-s * n) := by
  obtain hτ|hτ := le_or_gt (log a) τ
  · exact ⟨τ+1,by linarith,fun n => by simp [h hτ]⟩
  refine ⟨log a,hτ,fun n => ?_⟩
  rw [show -log a * n = -((n:ℝ)*log a) by ring,exp_neg,exp_nat_mul,
    exp_log (zero_lt_one.trans ha),inv_pow,mul_comm]

theorem Allowed.bound {w : V} (hw : Allowed a b τ w) (ha : 1 < a) (hb : 1 < b) :
    ∃ s : ℝ, τ < s ∧ ∀ n : ℕ, size a b n w ≤ max |w.1| |w.2| * exp (-s * n) := by
  obtain ⟨s,hs,hs'⟩ := individual ha hw.1
  obtain ⟨u,hu,hu'⟩ := individual hb hw.2
  refine ⟨min s u,lt_min hs hu,fun n => max_le ((hs' n).trans ?_) ((hu' n).trans ?_)⟩
  · exact mul_le_mul (le_max_left _ _)
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _))
        (Nat.cast_nonneg n))) (exp_pos _).le (le_max_of_le_left (abs_nonneg _))
  · exact mul_le_mul (le_max_right _ _)
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _))
        (Nat.cast_nonneg n))) (exp_pos _).le (le_max_of_le_left (abs_nonneg _))

private theorem vanishing {r B : ℝ} {Z : Type} [MetricSpace Z] {f : Z ≃ Z} {x y : Z}
    (ha : 1 < a) (hτ : log a ≤ τ) (hy : y ∈ FastLeaf f τ x)
    (h : ∀ n : ℕ, a⁻¹ ^ n * |r| ≤ B * dist (f.symm^[n] x) (f.symm^[n] y)) : r = 0 := by
  have hp := zero_lt_one.trans ha
  have ht := (scale_fast hp hτ hy).const_mul B
  rw [mul_zero] at ht
  suffices |r| ≤ 0 by exact abs_nonpos_iff.mp this
  apply ge_of_tendsto ht
  filter_upwards with n
  have hh := mul_le_mul_of_nonneg_left (h n) (pow_pos hp n).le
  rwa [inv_pow,mul_inv_cancel_left₀ (pow_ne_zero n hp.ne'),mul_left_comm _ B] at hh

theorem point_fast_iff (d : Data) (ha : 1 < a) (hb : 1 < b) (i : Bool)
    (hl : (if i then b else a) < d.l) (hτ : τ < log d.l) (x : X) (t : ℝ) (w : V) :
    let c := if i then b else a
    point d i c x t w ∈ FastLeaf (extension d ha hb i).toEquiv τ (lift d i c x) ↔
      Allowed a b τ w := by
  dsimp only
  obtain ⟨B,hB,h⟩ := patch_past d ha hb i hl x t w
  have ht := translated_fast d ha hb i hl hτ x t
  dsimp only at ht h
  rw [fastLeaf_eq] at ht ⊢
  rw [← SmoothDynamics.FastLeaves.leaf_eq ht,← fastLeaf_eq]
  constructor
  · intro hy
    exact ⟨fun h₁ => vanishing ha h₁ hy (B := B) (fun n => (le_max_left _ _).trans (h n).1),
      fun h₂ => vanishing hb h₂ hy (B := B) (fun n => (le_max_right _ _).trans (h n).1)⟩
  intro hw
  obtain ⟨s,hs,hs'⟩ := hw.bound ha hb
  have hp := zero_lt_one.trans_le hB
  refine ⟨s,hs,B * max |w.1| |w.2|,mul_nonneg hp.le (le_max_of_le_left (abs_nonneg _)),?_⟩
  filter_upwards with n
  rw [mul_assoc]
  exact (h n).2.trans (mul_le_mul_of_nonneg_left (hs' n) hp.le)

end
end LedrappierYoung.Fourier
