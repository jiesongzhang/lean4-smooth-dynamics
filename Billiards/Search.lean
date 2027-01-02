module

public import Billiards.RealNames

/-!
# Effective search for two simultaneous strict inequalities

A successful comparison certifies a strict inequality. A comparison
close to equality need never succeed. Pairing the index and the
precision keeps such a comparison from blocking the search.
-/

@[expose] public section
namespace Billiards.Effective
open Filter
open scoped Topology

variable {X : Type} [Primcodable X]

def isPositive (x : Number) := decide (x.2.1 < x.1)

theorem isPositive_comp : Computable isPositive :=
  Primrec.nat_lt.decide.to_comp.comp (Computable.fst.comp Computable.snd) Computable.fst

theorem isPositive_iff (x : Number) : isPositive x = true ↔ 0 < real x := by
  rw [isPositive,decide_eq_true_eq,real,mul_pos_iff_of_pos_right (by positivity),sub_pos]
  exact_mod_cast Iff.rfl

theorem Names.tests {f : X → ℝ} (hf : Names f) :
    ∃ t : X × ℕ → Bool, Computable t ∧
      (∀ x m, t (x,m) = true → 0 < f x) ∧
      ∀ x, 0 < f x → ∀ᶠ m in atTop, t (x,m) = true := by
  obtain ⟨P,hp,he⟩ := hf
  let v (z : X × ℕ) : Number := (0,1,z.2)
  have hv : Computable v := (Computable.const 0).pair
    ((Computable.const 1).pair Computable.snd)
  let t (z : X × ℕ) := isPositive (Effective.add (P z) (v z))
  have ht (x : X) (m : ℕ) : t (x,m) = true ↔ step m < real (P (x,m)) := by
    unfold t
    rw [isPositive_iff,real_add]
    have hm : real (v (x,m)) = -step m := by simp [v,real,step]
    rw [hm,← sub_eq_add_neg,sub_pos]
  refine ⟨t,isPositive_comp.comp (add_comp hp hv),?_,?_⟩
  · intro x m hm
    have h := (abs_le.mp (show |real (P (x,m)) - f x| ≤ step m by
      simpa only [Real.norm_eq_abs] using he x m)).2
    linarith [(ht x m).mp hm]
  · intro x hx
    have h₀ : Tendsto step atTop (𝓝 0) := by
      unfold step
      simpa only [inv_pow] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one
          (show (0:ℝ) ≤ 2⁻¹ by norm_num) (by norm_num))
    filter_upwards [h₀.eventually (gt_mem_nhds (half_pos hx))] with m hm
    apply (ht x m).mpr
    have h := (abs_le.mp (show |real (P (x,m)) - f x| ≤ step m by
      simpa only [Real.norm_eq_abs] using he x m)).1
    change step m < f x / 2 at hm
    linarith

theorem find_true {t : X → ℕ → Bool} (ht : Computable₂ t) (h : ∀ x, ∃ n, t x n = true) :
    ∃ f : X → ℕ, Computable f ∧ ∀ x, t x (f x) = true := by
  let p (x : X) (n : ℕ) := Part.some (t x n)
  let f (x : X) := Nat.rfind (p x)
  have hf : Partrec f := Partrec.rfind ht.partrec₂
  have hd (x : X) : (f x).Dom := by
    obtain ⟨n,hn⟩ := h x
    apply Nat.rfind_dom.mpr
    exact ⟨n,by simp [p,hn],fun {_} _ ↦ trivial⟩
  let g (x : X) := (f x).get (hd x)
  have hg (x : X) : g x ∈ f x := Part.get_mem (hd x)
  refine ⟨g,hf.of_eq_tot hg,fun x ↦ ?_⟩
  have hs := Nat.rfind_spec (p := p x) (hg x)
  obtain ⟨_,ha⟩ := hs
  exact ha

theorem choose_positive {u v : X × ℕ → ℝ} (hu : Names u) (hv : Names v)
    (h : ∀ x : X, ∃ k : ℕ, 0 < u (x,k) ∧ 0 < v (x,k)) :
    ∃ f : X → ℕ, Computable f ∧ ∀ x, 0 < u (x,f x) ∧ 0 < v (x,f x) := by
  obtain ⟨p,hp,ap,bp⟩ := hu.tests
  obtain ⟨q,hq,aq,bq⟩ := hv.tests
  let a (z : X × ℕ) := ((z.1,z.2.unpair.1),z.2.unpair.2)
  have hd : Computable (fun z : X × ℕ ↦ z.2.unpair) := Computable.unpair.comp Computable.snd
  have ha : Computable a :=
    (Computable.fst.pair (Computable.fst.comp hd)).pair (Computable.snd.comp hd)
  let t (x : X) (i : ℕ) := p (a (x,i)) && q (a (x,i))
  have ht : Computable₂ t := (Primrec.and.to_comp.comp (hp.comp ha) (hq.comp ha)).to₂
  have he (x : X) : ∃ i, t x i = true := by
    obtain ⟨k,hk,hk'⟩ := h x
    obtain ⟨m,hm,hm'⟩ := ((bp _ hk).and (bq _ hk')).exists
    exact ⟨Nat.pair k m,by simp [t,a,hm,hm']⟩
  obtain ⟨g,hg,hgood⟩ := find_true ht he
  refine ⟨fun x ↦ (g x).unpair.1,Computable.fst.comp (Computable.unpair.comp hg),?_⟩
  intro x
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp (hgood x)
  exact ⟨ap _ _ h₁,aq _ _ h₂⟩

end Billiards.Effective
