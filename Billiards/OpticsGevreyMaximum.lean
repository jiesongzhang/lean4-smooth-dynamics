module

public import Billiards.OpticsGevreyTransition
public import Billiards.Field

/-! # An exact maximum using the fixed simultaneous Gevrey transition -/

@[expose] public section
noncomputable section
namespace Billiards.Optics.Gevrey.Seal
open Real Set Rounding
open scoped ContDiff InnerProductSpace

def ramp := primitive transition
def offset := 1 - ramp 1

theorem ramp_deriv (t : ℝ) : HasDerivAt ramp (transition t) t :=
  primitive_deriv transition_smooth.continuous _

@[simp] theorem ramp_zero : ramp 0 = 0 := primitive_zero _

theorem ramp_smooth : ContDiff ℝ ∞ ramp := primitive_smooth transition_smooth

theorem offset_range : offset ∈ Icc (0:ℝ) 1 := by
  obtain ⟨u,_,he⟩ := variation ramp_deriv zero_lt_one
  rw [ramp_zero] at he
  unfold offset
  constructor <;> linarith [(transition_range u).1,(transition_range u).2]

theorem ramp_left {x : ℝ} (hx : x ≤ 0) : ramp x = 0 := by
  rcases hx.eq_or_lt with rfl|hx
  · exact ramp_zero
  obtain ⟨u,hu,he⟩ := variation ramp_deriv hx
  rw [ramp_zero,transition_left hu.2.le] at he
  linarith

theorem ramp_right {x : ℝ} (hx : 1 ≤ x) : ramp x = x - offset := by
  unfold offset
  rcases hx.eq_or_lt with hx|hx
  · rw [← hx]; ring
  obtain ⟨u,hu,he⟩ := variation ramp_deriv hx
  rw [transition_right hu.1.le] at he
  linarith

def soft (r x : ℝ) := r * ramp (x/r + offset)
def mixing (r x : ℝ) := transition (x/r + offset)
def smoothMax (r x y : ℝ) := y + soft r (x-y)

variable {r : ℝ}

theorem soft_smooth (r : ℝ) : ContDiff ℝ ∞ (soft r) :=
  contDiff_const.mul (ramp_smooth.comp ((contDiff_id.div_const r).add contDiff_const))

theorem mixing_smooth (r : ℝ) : ContDiff ℝ ∞ (mixing r) :=
  transition_smooth.comp ((contDiff_id.div_const r).add contDiff_const)

theorem mixing_mono (hr : 0 < r) : Monotone (mixing r) :=
  fun _ _ h ↦ transition_mono
    (add_le_add_left (div_le_div_of_nonneg_right h hr.le) _)

theorem mixing_range (r t : ℝ) : mixing r t ∈ Icc (0:ℝ) 1 :=
  transition_range _

theorem soft_deriv (hr : 0 < r) (x : ℝ) : HasDerivAt (soft r) (mixing r x) x := by
  have h := ((hasDerivAt_id' x).div_const r).add_const offset
  have hd := ((ramp_deriv _).comp x h).const_mul r
  convert hd using 1
  · rfl
  · unfold mixing
    field_simp

theorem soft_left (hr : 0 < r) {x : ℝ} (hx : x ≤ -r) : soft r x = 0 := by
  have hl : x/r ≤ -1 := (div_le_iff₀ hr).mpr (by linarith)
  unfold soft
  rw [ramp_left (by linarith [offset_range.2]),mul_zero]

theorem soft_right (hr : 0 < r) {x : ℝ} (hx : r ≤ x) : soft r x = x := by
  have hl : 1 ≤ x/r := (le_div_iff₀ hr).mpr (by linarith)
  unfold soft
  rw [ramp_right (by linarith [offset_range.1]),add_sub_cancel_right]
  field_simp

theorem soft_bounds (hr : 0 < r) (x : ℝ) : max 0 x ≤ soft r x ∧ soft r x ≤ max 0 x + r := by
  rcases le_or_gt x (-r) with hl|hl
  · rw [soft_left hr hl,max_eq_left (by linarith : x ≤ 0)]
    constructor <;> linarith
  rcases le_or_gt r x with hh|hh
  · rw [soft_right hr hh,max_eq_right (hr.le.trans hh)]
    constructor <;> linarith
  obtain ⟨u,hu,he⟩ := variation (soft_deriv hr) hl
  obtain ⟨v,hv,hf⟩ := variation (soft_deriv hr) hh
  rw [soft_left hr le_rfl] at he
  rw [soft_right hr le_rfl] at hf
  have h₁ := mul_nonneg (mixing_range r u).1 (sub_nonneg.mpr hl.le)
  have h₂ := mul_le_of_le_one_left (sub_nonneg.mpr hl.le) (mixing_range r u).2
  have h₃ := mul_le_of_le_one_left (sub_nonneg.mpr hh.le) (mixing_range r v).2
  exact ⟨max_le (by linarith) (by linarith),by linarith [le_max_right (0:ℝ) x]⟩

theorem left (hr : 0 < r) {x y : ℝ} (h : y+r ≤ x) : smoothMax r x y = x := by
  rw [smoothMax,soft_right hr (by linarith)]
  ring

theorem right (hr : 0 < r) {x y : ℝ} (h : x+r ≤ y) : smoothMax r x y = y := by
  rw [smoothMax,soft_left hr (by linarith),add_zero]

theorem bounds (hr : 0 < r) (x y : ℝ) :
    max x y ≤ smoothMax r x y ∧ smoothMax r x y ≤ max x y + r := by
  obtain ⟨h,h'⟩ := soft_bounds hr (x-y)
  rw [max_le_iff] at h
  unfold smoothMax
  refine ⟨max_le (by linarith [h.2]) (by linarith [h.1]),?_⟩
  rcases le_total x y with e|e
  · rw [max_eq_left (by linarith : x-y ≤ 0)] at h'
    linarith [le_max_right x y]
  · rw [max_eq_right (by linarith : 0 ≤ x-y)] at h'
    linarith [le_max_left x y]

theorem mixed_second {r : ℝ} (hr : 0 < r) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : ℝ) :
    deriv (deriv (fun t ↦ smoothMax r (f t) (g t))) x =
      deriv (deriv g) x + (deriv (mixing r) (f x - g x) * (deriv f x - deriv g x)^2 +
        mixing r (f x - g x) * (deriv (deriv f) x - deriv (deriv g) x)) := by
  have ha (t : ℝ) := (hf.differentiable (by simp) t).hasDerivAt
  have hb (t : ℝ) := (hg.differentiable (by simp) t).hasDerivAt
  have hc (t : ℝ) := ((show ContDiff ℝ ∞ (deriv f) from hf.deriv').differentiable (by simp) t).hasDerivAt
  have hd (t : ℝ) := ((show ContDiff ℝ ∞ (deriv g) from hg.deriv').differentiable (by simp) t).hasDerivAt
  have e : deriv (fun t ↦ smoothMax r (f t) (g t)) =
      fun t ↦ deriv g t + mixing r (f t - g t) * (deriv f t - deriv g t) := by
    funext t
    exact ((hb t).add ((soft_deriv hr _).comp t ((ha t).sub (hb t)))).deriv
  have hw := ((mixing_smooth r).differentiable (by simp) (f x - g x)).hasDerivAt
  have h := (hd x).add ((hw.comp x ((ha x).sub (hb x))).mul ((hc x).sub (hd x)))
  rw [e]
  exact h.deriv.trans (by simp only [Pi.sub_apply,Function.comp_apply]; ring)

theorem mixed_pos {r : ℝ} (hr : 0 < r) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : ℝ)
    (h₁ : 0 < deriv (deriv f) x) (h₂ : 0 < deriv (deriv g) x) :
    0 < deriv (deriv (fun t ↦ smoothMax r (f t) (g t))) x := by
  rw [mixed_second hr hf hg]
  have hw := mixing_range r (f x - g x)
  have hm : 0 ≤ deriv (mixing r) (f x - g x) := (mixing_mono hr).deriv_nonneg
  have he := mul_nonneg hm (sq_nonneg (deriv f x - deriv g x))
  rcases hw.1.eq_or_lt with e|e
  · rw [← e]; linarith
  · nlinarith [mul_pos e h₁,mul_nonneg (sub_nonneg.mpr hw.2) h₂.le]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F G : E → ℝ}

theorem mix {r : ℝ} (hr : 0 < r) (h : Positive F) (k : Positive G) :
    Positive (fun p ↦ smoothMax r (F p) (G p)) where
  smooth := k.smooth.add ((soft_smooth r).comp (h.smooth.sub k.smooth))
  second p v hv t := mixed_pos hr (h.along_smooth p v) (k.along_smooth p v) t
    (h.second p v hv t) (k.second p v hv t)

def merge (a b c d : ℝ) :=
  smoothMax gap (smoothMax gap a b) (smoothMax gap c d)

theorem merge_lower (a b c d : ℝ) :
    max (max a b) (max c d) ≤ merge a b c d :=
  (max_le_max (bounds gap_pos a b).1 (bounds gap_pos c d).1).trans
    (bounds gap_pos _ _).1

theorem merge_lt {a b c d : ℝ} (ha : a ≤ -1/20) (hb : b ≤ -1/20)
    (hc : c ≤ -1/20) (hd : d ≤ -1/20) : merge (exp a) (exp b) (exp c) (exp d) < 1 := by
  have h₁ := (bounds gap_pos (exp a) (exp b)).2.trans
    (add_le_add_left (max_le (exp_le_exp.mpr ha) (exp_le_exp.mpr hb)) gap)
  have h₂ := (bounds gap_pos (exp c) (exp d)).2.trans
    (add_le_add_left (max_le (exp_le_exp.mpr hc) (exp_le_exp.mpr hd)) gap)
  have h₃ := (bounds gap_pos (smoothMax gap (exp a) (exp b)) (smoothMax gap (exp c) (exp d))).2
  unfold merge
  have h := gap_pos
  have he : exp (-(1:ℝ)/20) + 4*gap = 1 := by unfold gap; ring
  linarith [max_le h₁ h₂]

theorem merge_one {a b c d : ℝ}
    (h : (a = 0 ∧ b ≤ -1/20 ∧ c ≤ -1/20 ∧ d ≤ -1/20) ∨
         (a ≤ -1/20 ∧ b = 0 ∧ c ≤ -1/20 ∧ d ≤ -1/20) ∨
         (a ≤ -1/20 ∧ b ≤ -1/20 ∧ c = 0 ∧ d ≤ -1/20) ∨
         (a ≤ -1/20 ∧ b ≤ -1/20 ∧ c ≤ -1/20 ∧ d = 0)) :
    merge (exp a) (exp b) (exp c) (exp d) = 1 := by
  have hp := gap_pos
  have he : exp (-(1:ℝ)/20) + 4*gap = 1 := by unfold gap; ring
  have small {x : ℝ} (hx : x ≤ -1/20) : exp x + gap ≤ 1 := by
    linarith [exp_le_exp.mpr hx]
  have pair {x y : ℝ} (hx : x ≤ -1/20) (hy : y ≤ -1/20) :
      smoothMax gap (exp x) (exp y) + gap ≤ 1 := by
    have hh := max_le (exp_le_exp.mpr hx) (exp_le_exp.mpr hy)
    linarith [(bounds gap_pos (exp x) (exp y)).2]
  unfold merge
  rcases h with ⟨rfl,hb,hc,hd⟩|⟨ha,rfl,hc,hd⟩|⟨ha,hb,rfl,hd⟩|⟨ha,hb,hc,rfl⟩
  · rw [exp_zero,left hp (small hb),left hp (pair hc hd)]
  · rw [exp_zero,right hp (small ha),left hp (pair hc hd)]
  · rw [exp_zero,left hp (small hd),right hp (pair ha hb)]
  · rw [exp_zero,right hp (small hc),right hp (pair ha hb)]

end Billiards.Optics.Gevrey.Seal
