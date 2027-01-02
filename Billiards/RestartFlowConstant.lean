module

public import Billiards.RestartFlowEnergy

/-!
# Equal flight time for a whole beam

Subdivision of the parameter interval converts the quadratic one-sided
variation estimate into exact constancy of the flight time.
-/

@[expose] public section

noncomputable section
namespace Billiards.Flow

open Entropy Optics

theorem subdivision {g : ℝ → ℝ} {C : ℝ}
    (h : ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1,
      g y - g x ≤ C * (y-x)^2)
    (s : ℝ) (hs : 0 ≤ s) (n : ℕ) (hn : (n:ℝ)*s ≤ 1) :
    |g ((n:ℝ)*s) - g 0| ≤ (n:ℝ)*(C*s^2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ] at hn ⊢
    have hn' : (n:ℝ)*s ≤ 1 := by linarith
    have hx : (n:ℝ)*s ∈ Set.Icc (0:ℝ) 1 := ⟨by positivity, hn'⟩
    have hy : ((n:ℝ)+1)*s ∈ Set.Icc (0:ℝ) 1 := ⟨by positivity, hn⟩
    have h₁ := h _ hx _ hy
    have h₂ := h _ hy _ hx
    have h₃ := abs_le.mp (ih hn')
    rw [abs_le]
    constructor <;> linarith

theorem quadratic_constant {g : ℝ → ℝ} {C : ℝ}
    (h : ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1,
      g y - g x ≤ C * (y-x)^2) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    g x = g 0 := by
  by_contra hne
  have hpos : 0 < |g x - g 0| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (C*x^2 / |g x - g 0|))
  obtain ⟨hn₀, hn₁⟩ := max_lt_iff.mp hn
  have ex : (n:ℝ)*(x/n) = x := by field_simp
  have bound := subdivision h (x/n) (div_nonneg hx.1 hn₀.le) n (by rw [ex]; exact hx.2)
  rw [ex] at bound
  have hr : (n:ℝ)*(C*(x/n)^2) = C*x^2/n := by field_simp
  rw [hr, le_div_iff₀ hn₀] at bound
  exact (not_lt_of_ge bound) (by rw [mul_comm]; exact (div_lt_iff₀ hpos).mp hn₁)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {O : Oval E} {f : Frame E} {n : ℕ} {y z : ℝ → ℝ}

theorem constant_duration {P : ℝ → ℕ → E} {L : ℝ}
    (h : ∀ x ∈ Set.Icc (0:ℝ) 1, Polygon O f n (y x) (z x) (P x))
    (hL : ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ x' ∈ Set.Icc (0:ℝ) 1, ∀ i ≤ n,
      ‖P x i - P x' i‖ ≤ L * |x-x'|)
    (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    duration f (P x) n = duration f (P 0) n := by
  refine quadratic_constant (g := fun u => duration f (P u) n)
    (C := (n:ℝ)*16*L^2) ?_ x hx
  intro u hu v hv
  have hdiff := (h u hu).duration_diff (h v hv) (hL v hv u hu)
  rw [mul_pow, sq_abs] at hdiff
  linarith

end Billiards.Flow
