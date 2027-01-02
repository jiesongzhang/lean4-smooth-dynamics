module

public import Billiards.EffectiveCutoff
public import Billiards.OpticsGevreyFormula
public import Billiards.OpticsGevreyMaximum
public import Billiards.Quadrature

@[expose] public section
noncomputable section

/-!
# Extending a grid sampler to real arguments

The derivative of the extended wall need not be globally bounded. A
coarse approximation of the input suffices to control its local size.
-/

namespace Billiards.Effective
open Rounding
open scoped ContDiff

variable {X : Type} [Primcodable X] {f : X → ℝ} {g : ℝ → ℝ}

theorem Names.natural (k : ℕ) : Names (fun _ : X ↦ (k:ℝ)) := by
  have h : Names (fun _ : X ↦ real (k,0,0)) := Names.dyadic (Computable.const _)
  simpa [real] using h

theorem local_error (hg : ContDiff ℝ ∞ g) (hd : ∀ t, |deriv g t| ≤ 1+|t|)
    {x y : ℝ} {a : ℕ} (hx : ‖x‖ ≤ 2^a) (hy : ‖y-x‖ ≤ 1) :
    ‖g y - g x‖ ≤ 2^(a+2)*‖y-x‖ := by
  have he (t : ℝ) : HasDerivAt (fun z ↦ g (x+z)) (deriv g (x+t)) t := by
    simpa only [Function.comp_def,mul_one] using
      ((hg.differentiable (by simp) (x+t)).hasDerivAt.comp t
        ((hasDerivAt_id' t).const_add x))
  obtain ⟨u,hu,hh⟩ := variation_origin he (y-x)
  rw [show x + (y-x) = y by ring,add_zero] at hh
  rw [hh,norm_mul,Real.norm_eq_abs (deriv g _)]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [Real.norm_eq_abs] at hx hy
  rw [pow_add]
  have ha : (1:ℝ) ≤ 2^a := one_le_pow₀ (by norm_num)
  linarith [hd (x+u),abs_add_le x u,abs_between hu]

theorem Sampled.at_names (h : Sampled g) (hg : ContDiff ℝ ∞ g)
    (hd : ∀ t, |deriv g t| ≤ 1+|t|) (hf : Names f) :
    Names (fun x ↦ g (f x)) := by
  obtain ⟨a,ha,hb⟩ := hf.bounded
  obtain ⟨P,hp,he⟩ := hf
  let m (z : X × ℕ) := a z.1 + 2 + z.2
  have hm : Computable m := Primrec.nat_add.to_comp.comp
    (Primrec.nat_add.to_comp.comp (ha.comp Computable.fst) (Computable.const 2)) Computable.snd
  refine (h.reindex (hp.comp (Computable.fst.pair hm))).diagonal ?_
  intro x n
  have hl : step (a x + 2 + n) ≤ 1 :=
    (inv_le_one₀ (by positivity : (0:ℝ) < 2^(a x + 2 + n))).mpr (one_le_pow₀ (by norm_num))
  have hh := he x (a x + 2 + n)
  exact (local_error hg hd (hb x) (hh.trans hl)).trans
    ((mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ 2^(a x + 2))).trans_eq
      (lipschitz_budget (a x + 2) n))

end Billiards.Effective

/-! # A certified evaluator for the smooth maximum of the four walls -/

namespace Billiards.Optics.Gevrey.Seal
open Effective
open Rounding (gap gap_pos)
variable {I : Type} [Primcodable I] {a b : I → ℝ}

theorem ramp_names (h : Names a) : Names (fun i ↦ ramp (a i)) := by
  have hs : Sampled ramp := integrate_all transition_all
    (transition_name.apply (show Names real from Names.dyadic Computable.id))
  refine hs.at_names ramp_smooth (fun t ↦ ?_) h
  rw [(ramp_deriv t).deriv,abs_of_nonneg (transition_range t).1]
  exact (transition_range t).2.trans (le_add_of_nonneg_right (abs_nonneg _))

theorem gap_names : Names (fun _ : I ↦ gap) := by
  have hh : Names (fun _ : I ↦ (20:ℝ)) := by
    simpa using (Names.natural (X := I) 20)
  have ht : Names (fun _ : I ↦ (4:ℝ)) := by
    simpa using (Names.natural (X := I) 4)
  have h := (Names.one.neg.quotient hh (fun _ ↦ by norm_num)).exponential
  exact (Names.one.sub h).quotient ht (fun _ ↦ by norm_num)

theorem max_names (ha : Names a) (hb : Names b) :
    Names (fun i ↦ smoothMax gap (a i) (b i)) := by
  have h : Names (fun _ : I ↦ offset) := Names.one.sub (ramp_names Names.one)
  have hu := ((ha.sub hb).quotient gap_names (fun _ ↦ gap_pos)).add h
  exact hb.add (gap_names.multiply (ramp_names hu))

theorem merge_names {c d : I → ℝ} (ha : Names a) (hb : Names b) (hc : Names c) (hd : Names d) :
    Names (fun i ↦ merge (a i) (b i) (c i) (d i)) :=
  max_names (max_names ha hb) (max_names hc hd)

end Billiards.Optics.Gevrey.Seal

/-!
## Computing the extension of an optical arc

Only the initial height and the slope on the short arc are needed. The
slope is sampled after clipping the argument into the given interval.
The hypothesis is local even when the extended graph is sampled on all
of the real line.
-/

namespace Billiards.Optics.Gevrey.Seal
open Effective Rounding
open scoped ContDiff

variable {J : Collar} {g : ℝ → ℝ}

structure CollarNames (J : Collar) : Prop where
  left : Names (fun _ : Number ↦ J.a)
  right : Names (fun _ : Number ↦ J.b)

theorem sample_clamp (h : CollarNames J) : Sampled (clamp J) := by
  have hd : Names real := Names.dyadic Computable.id
  have hw := h.right.sub h.left
  have ha := transition_name.apply ((hd.add h.right).quotient hw (fun _ ↦ sub_pos.mpr J.gap))
  have hb := transition_name.apply ((h.right.sub hd).quotient hw (fun _ ↦ sub_pos.mpr J.gap))
  exact integrate_all (gate_all J) (ha.multiply hb)

structure ArcNames (J : Collar) (g : ℝ → ℝ) : Prop where
  center : Names (fun _ : Number ↦ g 0)
  slope : ∀ t : Number → ℝ, Names t → (∀ d, |t d| ≤ J.b) → Names (fun d ↦ deriv g (t d))

theorem sample_velocity (hj : CollarNames J) (h : ArcNames J g) : Sampled (velocity J g) := by
  have hc : Names (fun d : Number ↦ clamp J (real d)) := sample_clamp hj
  have hd : Names real := Names.dyadic Computable.id
  have ht : Names (fun _ : Number ↦ (32:ℝ)) := by simpa using (Names.natural (X := Number) 32)
  exact (h.slope _ hc (fun _ ↦ clamp_range _ _)).add
    ((hd.sub hc).quotient ht (fun _ ↦ by norm_num))

theorem bounded_acceleration (h : Arc J g) (hg : Jets {x | |x| ≤ J.b} g) :
    ∃ C : ℝ, ∀ x, ‖deriv (velocity J g) x‖ ≤ C := by
  obtain ⟨D,_,hD⟩ := hg.order 2 (by norm_num)
  refine ⟨weight D 2 2 + 1,fun x ↦ ?_⟩
  have hd := ((show ContDiffAt ℝ ∞ (deriv g) (clamp J x) from
    (h.smooth _ (clamp_range J x)).derivWithin le_rfl).differentiableAt (by simp)).hasDerivAt
  have hs := clamp_deriv J x
  have hv : HasDerivAt (velocity J g)
      (deriv (deriv g) (clamp J x) * gate J x + (1-gate J x)/32) x :=
    (hd.comp x hs).add (((hasDerivAt_id' x).sub hs).div_const _)
  have ha := hD 2 (clamp J x) (clamp_range J x)
  rw [show (2:ℕ) = 1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one] at ha
  rw [hv.deriv]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul,Real.norm_eq_abs (gate J x),abs_of_nonneg (gate_range J x).1]
    exact (mul_le_of_le_one_right (norm_nonneg _) (gate_range J x).2).trans ha
  · rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith [(gate_range J x).1,(gate_range J x).2]

theorem sample_wall (h : Arc J g) (hg : Jets {x | |x| ≤ J.b} g)
    (hj : CollarNames J) (ha : ArcNames J g) : Sampled (wall h).g := by
  obtain ⟨C,hC⟩ := bounded_acceleration h hg
  have hs : Names (fun d : Number ↦ primitive (velocity J g) (real d)) :=
    sample_primitive (velocity_smooth h) (sample_velocity hj ha) hC
  exact ha.center.add hs

theorem wall_growth (h : Arc J g) (x : ℝ) : |deriv (wall h).g x| ≤ 1+|x| := by
  change |deriv (extendGraph J g) x| ≤ _
  rw [(extended_deriv h x).deriv,velocity]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 32)]
  linarith [h.slope _ (clamp_range J x),(abs_clamp J x).2,abs_nonneg x]

end Billiards.Optics.Gevrey.Seal

/-!
## Recovering optical slopes on the closed strip

At the endpoints of the interval the standard symmetric difference would
query the unknown extension. First shrink the interval by a factor 1-h,
then take a symmetric difference of width 2bh. Both queries remain in
the original interval even when the input is an endpoint.
-/

namespace Billiards.Optics.Gevrey.Seal
open Effective Rounding Set
open scoped ContDiff
variable {J : Collar} {g : ℝ → ℝ}

def lo (b x h : ℝ) := (1-h)*x-h*b
def hi (b x h : ℝ) := (1-h)*x+h*b

theorem inner_pair {x b h : ℝ} (hb : 0 < b) (hx : |x| ≤ b) (hp : 0 < h) (hs : h ≤ 1) :
    lo b x h < hi b x h ∧
    ∀ t ∈ Icc (lo b x h) (hi b x h), |t| ≤ b ∧ ‖t-x‖ ≤ h*(2*b) := by
  unfold lo hi
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  refine ⟨by linarith [mul_pos hp hb],fun t ht ↦ ?_⟩
  have h₁ := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hs)
  have h₂ := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hs)
  have h₃ := mul_le_mul_of_nonneg_left hl hp.le
  have h₄ := mul_le_mul_of_nonneg_left hu hp.le
  rw [Real.norm_eq_abs,abs_le,abs_le]
  constructor <;> constructor <;> linarith [ht.1,ht.2]

theorem secant_error {x h C : ℝ} (hg : Jets {t | |t| ≤ J.b} g)
    (hc : ∀ t, |t| ≤ J.b → ‖deriv (deriv g) t‖ ≤ C) (hx : |x| ≤ J.b)
    (hp : 0 < h) (hs : h ≤ 1) :
    ‖(g (hi J.b x h) - g (lo J.b x h)) / (hi J.b x h - lo J.b x h) - deriv g x‖ ≤
      C*(2*J.b)*h := by
  obtain ⟨hlt,hin⟩ := inner_pair (J.positive.trans J.gap) hx hp hs
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope g (deriv g) hlt
    (fun t ht ↦ (hg.smooth _ (hin t ht).1).continuousAt.continuousWithinAt)
    (fun t ht ↦ ((hg.smooth _ (hin t (Ioo_subset_Icc_self ht)).1).differentiableAt
      (by simp)).hasDerivAt)
  have hd (t : ℝ) (ht : t ∈ Icc (-J.b) J.b) : HasDerivAt (deriv g) (deriv (deriv g) t) t :=
    ((hg.diff.smooth t (abs_le.mpr ht)).differentiableAt (by simp)).hasDerivAt
  obtain ⟨hum,hux⟩ := hin u (Ioo_subset_Icc_self hu)
  rw [← he]
  have hl := (convex_Icc (-J.b) J.b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht ↦ (hd t ht).hasDerivWithinAt) (fun t ht ↦ hc t (abs_le.mpr ht))
    (abs_le.mp hx) (abs_le.mp hum)
  exact hl.trans ((mul_le_mul_of_nonneg_left hux ((norm_nonneg _).trans (hc x hx))).trans_eq
    (by ring))

/-- This is a pointwise evaluation hypothesis solely for the given short
arc. All requested arguments must lie in the closed strip. -/
def LocalValues (J : Collar) (g : ℝ → ℝ) : Prop :=
  ∀ t : Number × ℕ → ℝ, Names t → (∀ d, |t d| ≤ J.b) → Names (fun d ↦ g (t d))

theorem LocalValues.arc_names (h : LocalValues J g) (hj : CollarNames J)
    (hg : Jets {t | |t| ≤ J.b} g) : ArcNames J g := by
  have hb := J.positive.trans J.gap
  have h₀ : Names (fun _ : Number × ℕ ↦ (0:ℝ)) := by
    simpa using (Names.natural (X := Number × ℕ) 0)
  refine ⟨(h _ h₀ (fun _ ↦ by simpa using hb.le)).reindex
    (Computable.id.pair (Computable.const 0)),?_⟩
  intro t ht hx
  obtain ⟨D,_,hD⟩ := hg.order 2 (by norm_num)
  let C := weight D 2 2
  have hc (x : ℝ) (hu : |x| ≤ J.b) : ‖deriv (deriv g) x‖ ≤ C := by
    have ha := hD 2 x hu
    rw [show (2:ℕ) = 1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one] at ha
    exact ha
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (C*(2*J.b)) (show (1:ℝ) < 2 by norm_num)
  let r (z : Number × ℕ) := step (k+z.2)
  have hr : Names r := by
    have hm : Computable (fun z : Number × ℕ ↦ k+z.2) :=
      Primrec.nat_add.to_comp.comp (Computable.const k) Computable.snd
    have ha : Names (fun z : Number × ℕ ↦ real (1,0,k+z.2)) :=
      Names.dyadic ((Computable.const 1).pair ((Computable.const 0).pair hm))
    simpa [r,step,real] using ha
  have hp (z : Number × ℕ) : 0 < r z := step_pos _
  have hs (z : Number × ℕ) : r z ≤ 1 :=
    (inv_le_one₀ (by positivity : (0:ℝ) < 2^(k+z.2))).mpr (one_le_pow₀ (by norm_num))
  have ha := (Names.one.sub hr).multiply (ht.reindex Computable.fst)
  have hw := hr.multiply (hj.right.reindex Computable.fst)
  have hh (z : Number × ℕ) := inner_pair hb (hx z.1) (hp z) (hs z)
  have hL := h _ (ha.sub hw) (fun z ↦ ((hh z).2 _ ⟨le_rfl,(hh z).1.le⟩).1)
  have hR := h _ (ha.add hw) (fun z ↦ ((hh z).2 _ ⟨(hh z).1.le,le_rfl⟩).1)
  have hm := (hR.sub hL).quotient ((ha.add hw).sub (ha.sub hw))
    (fun z ↦ sub_pos.mpr (hh z).1)
  refine hm.diagonal (fun x n ↦ ?_)
  exact (secant_error hg hc (hx x) (hp (x,n)) (hs (x,n))).trans
    ((mul_le_mul_of_nonneg_right hk.le (hp (x,n)).le).trans_eq (lipschitz_budget k n))

end Billiards.Optics.Gevrey.Seal
