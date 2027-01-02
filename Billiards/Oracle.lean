module

public import Billiards.Jet

/-!
# Uniform derivative evaluation with one dyadic query

A name for x returns a dyadic number within 2⁻ᵐ on request m. The two
programs below respectively choose m and evaluate the desired derivative
given the reply. Both programs are uniform in the order and precision.
-/

@[expose] public section
namespace Billiards.Effective
open scoped ContDiff

def Sampled (f : ℝ → ℝ) : Prop :=
  ∃ S : Samples, Computable S ∧ ∀ x n, ‖real (S (x,n)) - f (real x)‖ ≤ step n

def Majorized (f : ℝ → ℝ) : Prop :=
  ∃ b : ℕ → ℕ, Computable b ∧ ∀ k t, ‖iteratedDeriv (k+1) f t‖ ≤ 2^(b k)

def SmoothName (f : ℝ → ℝ) : Prop :=
  ∃ (μ : ℕ × ℕ → ℕ) (P : Queries → Number), Computable μ ∧ Computable P ∧
    ∀ (k n : ℕ) (x : ℝ) (d : Number), ‖real d - x‖ ≤ step (μ (k,n)) →
      ‖real (P (k,d,n)) - iteratedDeriv k f x‖ ≤ step n

theorem from_samples {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hs : Sampled f) (hb : Majorized f) : SmoothName f := by
  obtain ⟨S,hc,he⟩ := hs
  obtain ⟨b,hb,hu⟩ := hb
  let μ (p : ℕ × ℕ) := b p.1 + (p.2+1)
  let lift (z : Queries) : Queries := (z.1,z.2.1,z.2.2+1)
  have hm : Computable μ := Primrec.nat_add.to_comp.comp
    (hb.comp Computable.fst) (Computable.succ.comp Computable.snd)
  have ht : Computable lift :=
    Computable.fst.pair ((Computable.fst.comp Computable.snd).pair
      (Computable.succ.comp (Computable.snd.comp Computable.snd)))
  refine ⟨μ,estimate S b ∘ lift,hm,(estimate_comp hc hb).comp ht,?_⟩
  intro k n x d hd
  have hk : ContDiff ℝ ∞ (iteratedDeriv k f) := by
    rw [iteratedDeriv_eq_iterate]
    exact hf.iterate_deriv k
  have h₁ := estimate_error hf he hu d k (n+1)
  have h₂ : ‖iteratedDeriv k f (real d) - iteratedDeriv k f x‖ ≤ step (n+1) := by
    have h := hu k
    simp only [iteratedDeriv_succ] at h
    refine (lip hk h x (real d)).trans ?_
    exact (mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq (lipschitz_budget (b k) (n+1))
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add h₁ h₂).trans_eq (half_step n))

theorem input_precision {f : ℝ → ℝ} (h : SmoothName f) :
    ∃ (μ : ℕ × ℕ → ℕ) (P : Queries → Number), Computable μ ∧ Computable P ∧
    ∀ x : ℝ, ∀ a : ℕ → Number, (∀ m, ‖real (a m) - x‖ ≤ step m) →
      ∀ k n, ‖real (P (k,a (μ (k,n)),n)) - iteratedDeriv k f x‖ ≤ step n := by
  obtain ⟨μ,P,hm,hp,he⟩ := h
  exact ⟨μ,P,hm,hp,fun x a ha k n ↦ he k n x _ (ha _)⟩

end Billiards.Effective
