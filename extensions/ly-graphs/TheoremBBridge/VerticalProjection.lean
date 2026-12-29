import TheoremBBridge.VerticalInverse
import TheoremBBridge.VerticalCurves

/-!
# Strong graphs by taking one linear coordinate as parameter

The strong arc has coordinates z and u. We invert u on a common
interval and obtain the derivative bounds by the chain rule.
-/

open Set Filter LedrappierYoung.StrongArc
open scoped Topology ContDiff

namespace LedrappierYoung.Vertical

noncomputable section

namespace ArcInverse

variable {u v : ℝ → ℝ} {r k x y : ℝ}


variable {X : Type} {chart : ℝ × ℝ → X} {arc : X → ℝ → X}
    {z w : ℝ → ℝ} {t ρ H : ℝ}

theorem strong (hr : 0 < r) (hk : 0 < k) (hh : 2*ρ < k*r) (hH : k⁻¹ ≤ H)
    (hy : y ∈ Icc (-ρ) ρ) (hy' : u 0 = y) (ht : z 0 = t)
    (h : ∀ s ∈ Icc (-r) r, HasDerivAt u (v s) s ∧ k ≤ |v s|)
    (hz : ∀ s ∈ Icc (-r) r, HasDerivAt z (w s) s ∧ |w s| ≤ |v s| / 3)
    (he : ∀ s ∈ Icc (-r) r, chart (z s,u s) = arc (chart (t,y)) s) :
    Nonempty (StrongTrace arc chart ρ H t y) := by
  obtain ⟨g,hg,hg'⟩ := exists_inverse hr hk h
  have hs (b : ℝ) (hb : b ∈ Icc (-ρ) ρ) : b ∈ Ioo (u 0 - k*r) (u 0 + k*r) := by
    rw [hy']
    constructor <;> linarith [hy.1,hy.2,hb.1,hb.2]
  rw [hy'] at hg
  refine ⟨⟨z ∘ g,g,by rw [Function.comp_apply,hg,ht],hg,?_,?_,?_⟩⟩
  · intro b hb
    obtain ⟨hm,_,hd⟩ := hg' _ (hs b hb)
    refine ⟨_,(hz _ hm).1.comp _ hd,?_⟩
    rw [abs_mul,abs_inv,← div_eq_mul_inv,div_le_iff₀ (hk.trans_le (h _ hm).2)]
    exact (hz _ hm).2.trans_eq (by ring)
  · intro b hb
    obtain ⟨hm,_,hd⟩ := hg' _ (hs b hb)
    exact ⟨_,hd,(abs_inv _).trans_le ((inv_anti₀ hk (h _ hm).2).trans hH)⟩
  · intro b hb
    obtain ⟨hm,hu,_⟩ := hg' _ (hs b hb)
    have hh' := he _ hm
    rw [hu] at hh'
    exact hh'

end ArcInverse
end
end LedrappierYoung.Vertical
