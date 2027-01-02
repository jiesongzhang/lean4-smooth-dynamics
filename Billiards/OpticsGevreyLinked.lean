module

public import Billiards.OpticsGevreyClosure
public import Billiards.OpticsGevreyElementary
public import Billiards.OpticsGevreyPower

@[expose] public section

/-!
# Scalar Gevrey differential equations

The right hand side can be built by finitely many algebraic operations,
compositions and division by a strictly positive quantity. The constants
are independent of the order N up to which derivatives have been found.
-/

noncomputable section
open Set
open scoped ContDiff

namespace Billiards.Optics.Gevrey

structure Linked (S : Set ℝ) (r f : ℝ → ℝ) : Prop where
  smooth : ∀ x ∈ S, ContDiffAt ℝ ∞ f x
  bound : ∀ s : ℝ, 1 < s → ∀ A : ℝ, 1 ≤ A → ∃ C R : ℝ, 1 ≤ C ∧ 1 ≤ R ∧
    ∀ B ≥ R, ∀ x ∈ S, ∀ N, Control A B s N r x → Control C B s N f x

variable {f g r : ℝ → ℝ} {S T : Set ℝ}

theorem Jets.link (h : Jets S f) (r : ℝ → ℝ) : Linked S r f := by
  refine ⟨h.smooth,?_⟩
  intro s hs _ _
  obtain ⟨C,hC,hc⟩ := h.control hs
  exact ⟨C,C,hC,hC,fun B hB x hx N _ => hc B hB x hx N⟩

theorem linked_self (S : Set ℝ) (hr : ContDiff ℝ ∞ r) : Linked S r r :=
  ⟨fun _ _ => hr.contDiffAt,fun _ _ A hA => ⟨A,1,hA,le_rfl,fun _ _ _ _ _ h => h⟩⟩

namespace Linked

theorem continuousOn (h : Linked S r f) : ContinuousOn f S :=
  fun x hx => (h.smooth x hx).continuousAt.continuousWithinAt

theorem add (h : Linked S r f) (k : Linked S r g) : Linked S r (fun x => f x + g x) := by
  refine ⟨fun x hx => (h.smooth x hx).add (k.smooth x hx),?_⟩
  intro s hs A hA
  obtain ⟨C,R,hC,hR,hc⟩ := h.bound s hs A hA
  obtain ⟨D,T,hD,_,hd⟩ := k.bound s hs A hA
  refine ⟨C+D,max R T,by linarith,hR.trans (le_max_left _ _),?_⟩
  intro B hB x hx N hr n hn
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hB
  have hu := hc B h₁ x hx N hr n hn
  have hv := hd B h₂ x hx N hr n hn
  change ‖iteratedDeriv (n+1) (f+g) x‖ ≤ _
  rw [iteratedDeriv_add ((h.smooth x hx).of_le (by simp)) ((k.smooth x hx).of_le (by simp))]
  exact (norm_add_le _ _).trans ((add_le_add hu hv).trans_eq (by ring))

theorem neg (h : Linked S r f) : Linked S r (fun x => -f x) := by
  refine ⟨fun x hx => (h.smooth x hx).neg,?_⟩
  intro s hs A hA
  obtain ⟨C,R,hC,hR,hc⟩ := h.bound s hs A hA
  refine ⟨C,R,hC,hR,?_⟩
  intro B hB x hx N hr n hn
  change ‖iteratedDeriv (n+1) (-f) x‖ ≤ _
  rw [iteratedDeriv_neg,norm_neg]
  exact hc B hB x hx N hr n hn

theorem sub (h : Linked S r f) (k : Linked S r g) : Linked S r (fun x => f x - g x) :=
  by simpa only [sub_eq_add_neg] using h.add k.neg

theorem outer (h : Linked S r g) (k : Jets T f) (hg : MapsTo g S T) :
    Linked S r (fun x => f (g x)) := by
  refine ⟨fun x hx => (k.smooth _ (hg hx)).comp _ (h.smooth x hx),?_⟩
  intro s hs A hA
  obtain ⟨C,R,hC,hR,hc⟩ := h.bound s hs A hA
  obtain ⟨D,hD,hd⟩ := k.reserved hs
  refine ⟨C*D,max R (C*D*budget s),one_le_mul_of_one_le_of_one_le hC hD,
    hR.trans (le_max_left _ _),?_⟩
  intro B hB x hx N hr
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hB
  have hb := hR.trans h₁
  exact composition (k.smooth _ (hg hx)) (h.smooth x hx) hs (by positivity)
    (by positivity) (by positivity) h₂ (fun j => hd j _ (hg hx)) (hc B h₁ x hx N hr)

theorem comp (h : Linked S r g) (hs : IsCompact S) (k : Global f) :
    Linked S r (fun x => f (g x)) :=
  h.outer (k _ (hs.image_of_continuousOn h.continuousOn)) (mapsTo_image g S)

theorem square (h : Linked S r g) (hs : IsCompact S) :
    Linked S r (fun x => g x * g x) :=
  h.comp hs (f := fun x => x*x) fun _ ht => (id_global _ ht).mul (id_global _ ht)

theorem mul (h : Linked S r f) (k : Linked S r g) (hs : IsCompact S) :
    Linked S r (fun x => f x * g x) := by
  have hh := (((h.add k).square hs).sub ((h.sub k).square hs)).comp hs
    (f := fun x => x/4) (fun _ ht => (id_global _ ht).div_const _)
  convert hh using 1
  funext x
  ring

theorem inv (h : Linked S r f) (hs : IsCompact S) (hp : ∀ x ∈ S, 0 < f x) :
    Linked S r (fun x => (f x)⁻¹) := by
  have hh := power_jets (hs.image_of_continuousOn h.continuousOn)
    (by rintro _ ⟨x,hx,rfl⟩; exact hp x hx) (by norm_num : |(-1:ℝ)| ≤ 1)
  simpa only [power,Real.rpow_neg_one] using h.outer hh (mapsTo_image f S)

end Linked

theorem linked_ode (hr : ContDiff ℝ ∞ r) (hs : IsCompact S)
    (h : Linked S r (deriv r)) : Jets S r := by
  obtain ⟨a,ha⟩ := hs.exists_bound_of_continuousOn h.continuousOn
  let A := max 1 a
  have hA : 1 ≤ A := le_max_left _ _
  apply Jets.of_control hs (fun _ _ => hr.contDiffAt)
  intro s ht
  obtain ⟨C,R,hC,hR,hc⟩ := h.bound s ht A hA
  let B := max R C
  have hb : R ≤ B := le_max_left _ _
  have hB := hR.trans hb
  refine ⟨A,B,hA,hB,?_⟩
  intro x hx N
  induction N with
  | zero => intro n hn; omega
  | succ N ih =>
    intro n hn
    cases n with
    | zero =>
      have hu := (ha x hx).trans (show a ≤ A from le_max_right _ _)
      simpa [fac] using hu
    | succ n =>
      have hu := hc B hb x hx N ih n (by omega)
      rw [← iteratedDeriv_succ'] at hu
      have hf : fac s n ≤ fac s (n+1) := by
        have hh : (n.factorial:ℝ) ≤ ((n+1).factorial:ℝ) := by
          exact_mod_cast Nat.factorial_le (by omega : n ≤ n+1)
        exact Real.rpow_le_rpow (by positivity) hh (by linarith)
      have hv : C ≤ A*B := (show C ≤ B from le_max_right _ _).trans
        (le_mul_of_one_le_left (by positivity) hA)
      rw [pow_succ',← mul_assoc A]
      exact hu.trans (mul_le_mul (mul_le_mul_of_nonneg_right hv (by positivity)) hf
        (fac_pos _ _).le (by positivity))


/-!
# First derivatives of elementary implicit equations

Track two partial derivatives along an arbitrary smooth solution. The
three expressions have common estimates in the sense needed by the
scalar differential equation theorem.
-/

def Track (S : Set ℝ) (r : ℝ → ℝ) (F : ℝ → ℝ → ℝ) : Prop :=
  Linked S r (fun t => F t (r t)) ∧
    ∃ u v : ℝ → ℝ, Linked S r u ∧ Linked S r v ∧
      ∀ (x t : ℝ) (a b : ℝ → ℝ) (m n : ℝ), a x = t → b x = r t →
        HasDerivAt a m x → HasDerivAt b n x →
        HasDerivAt (fun y => F (a y) (b y)) (u t*m + v t*n) x

variable {F G : ℝ → ℝ → ℝ}

namespace Track

theorem fst (r : ℝ → ℝ) (hs : IsCompact S) : Track S r (fun t _ => t) := by
  refine ⟨(id_global _ hs).link _,fun _ => 1,fun _ => 0,
    (const_jets _ _).link _,(const_jets _ _).link _,?_⟩
  intro x t a b m n _ _ ha _
  simpa only [one_mul,zero_mul,add_zero] using ha

theorem snd (S : Set ℝ) (hr : ContDiff ℝ ∞ r) : Track S r (fun _ x => x) := by
  refine ⟨linked_self _ hr,fun _ => 0,fun _ => 1,
    (const_jets _ _).link _,(const_jets _ _).link _,?_⟩
  intro x t a b m n _ _ _ hb
  simpa only [one_mul,zero_mul,zero_add] using hb

theorem add (h : Track S r F) (k : Track S r G) :
    Track S r (fun t x => F t x + G t x) := by
  obtain ⟨f,u,v,hu,hv,hf⟩ := h
  obtain ⟨g,w,z,hw,hz,hg⟩ := k
  refine ⟨f.add g,_,_,hu.add hw,hv.add hz,?_⟩
  intro x t a b m n he hd ha hb
  have h := (hf x t a b m n he hd ha hb).add (hg x t a b m n he hd ha hb)
  convert! h using 1
  ring

theorem sub (h : Track S r F) (k : Track S r G) :
    Track S r (fun t x => F t x - G t x) := by
  obtain ⟨f,u,v,hu,hv,hf⟩ := h
  obtain ⟨g,w,z,hw,hz,hg⟩ := k
  refine ⟨f.sub g,_,_,hu.sub hw,hv.sub hz,?_⟩
  intro x t a b m n he hd ha hb
  have h := (hf x t a b m n he hd ha hb).sub (hg x t a b m n he hd ha hb)
  convert! h using 1
  ring

theorem mul (h : Track S r F) (k : Track S r G) (hs : IsCompact S) :
    Track S r (fun t x => F t x * G t x) := by
  obtain ⟨f,u,v,hu,hv,hf⟩ := h
  obtain ⟨g,w,z,hw,hz,hg⟩ := k
  refine ⟨f.mul g hs,_,_,(hu.mul g hs).add (f.mul hw hs),(hv.mul g hs).add (f.mul hz hs),?_⟩
  intro x t a b m n he hd ha hb
  have h := (hf x t a b m n he hd ha hb).mul (hg x t a b m n he hd ha hb)
  rw [he,hd] at h
  convert! h using 1
  ring

theorem comp (h : Track S r F) (hs : IsCompact S) (k : Global f) :
    Track S r (fun t x => f (F t x)) := by
  obtain ⟨g,u,v,hu,hv,hg⟩ := h
  have h' := g.comp hs (f := deriv f) (fun _ ht => (k _ ht).diff)
  refine ⟨g.comp hs k,_,_,h'.mul hu hs,h'.mul hv hs,?_⟩
  intro x t a b m n he hd ha hb
  have hf : ContDiffAt ℝ ∞ f (F (a x) (b x)) :=
    (k {F (a x) (b x)} isCompact_singleton).smooth _ rfl
  have hh := (hf.differentiableAt (by simp)).hasDerivAt.comp x (hg x t a b m n he hd ha hb)
  change HasDerivAt _ (deriv f (F (a x) (b x)) * _) x at hh
  rw [he,hd] at hh
  convert! hh using 1
  ring

theorem implicit (h : Track S r F) (hs : IsCompact S) (hr : ContDiff ℝ ∞ r)
    (he : ∀ t, F t (r t) = 1)
    (hp : ∀ t, 0 < deriv (F t) (r t)) : Jets S r := by
  obtain ⟨_,u,v,hu,hv,hd⟩ := h
  have hu' (t : ℝ) : u t + v t * deriv r t = 0 := by
    have hx := hd t t (fun x => x) r _ _ rfl rfl (hasDerivAt_id' t)
      ((hr.differentiable (by simp) t).hasDerivAt)
    have hy : HasDerivAt (fun y => F y (r y)) 0 t := by
      simp_rw [he]
      exact hasDerivAt_const t _
    simpa using hx.unique hy
  have hv' (t : ℝ) : 0 < v t := by
    have hx := hd (r t) t (fun _ => t) (fun x => x) 0 1 rfl rfl
      (hasDerivAt_const _ _) (hasDerivAt_id' _)
    have hh : deriv (F t) (r t) = v t := by simpa using hx.deriv
    exact hh ▸ hp t
  apply linked_ode hr hs
  have hh := hu.neg.mul (hv.inv hs (fun t _ => hv' t)) hs
  have hq : deriv r = fun t => -u t * (v t)⁻¹ := by
    funext t
    rw [← div_eq_mul_inv,eq_div_iff (hv' t).ne']
    linarith [hu' t]
  rw [hq]
  exact hh

end Track
end Billiards.Optics.Gevrey
