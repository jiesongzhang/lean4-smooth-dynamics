import PesinBridge.CInnerLeaf
import PesinBridge.TubeMeasurable
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Uniform inner radii on a positive-measure block

Each pointwise radius and each eventual bound can be uniformized using
rational and integer witnesses. The underlying tests concern only closed
tubes and the ambient distance, avoiding any measurable selection of a
leaf parametrization.
-/

open Set Metric MeasureTheory Filter Topology

namespace InvariantGraphs

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {f : X ≃ X} {F : Y ≃ Y}
    {t s r u R δ C : ℝ} {x : X} {φ : X → Y}

/-- A pairwise contraction estimate isolates the central branch of any
smaller tube, with a strict margin to its boundary. -/
theorem tube_half_of_contraction (hR : 0 < R) (hr : R ≤ r) (hC : 0 < C)
    {v : ℝ} (hv : t < v)
    (hcon : ∀ y ∈ Tube f t r x, ∀ z ∈ Tube f t r x, ∀ n : ℕ,
        dist (f.symm^[n] y) (f.symm^[n] z) ≤ C * dist y z * Real.exp (-v * n))
    (hδ : δ < (R/2) / C) :
    ∀ y ∈ Tube f t R x, dist x y < δ → y ∈ Tube f t (R/2) x := by
  intro y hy hxy n
  have hx : x ∈ Tube f t r x := fun i => by
    rw [dist_self]
    exact mul_nonneg (hR.le.trans hr) (Real.exp_pos _).le
  have hh := hcon x hx y (tube_mono hr hy) n
  apply hh.trans
  refine mul_le_mul ?_ (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hv.le) (Nat.cast_nonneg _))) (Real.exp_pos _).le
      (half_pos hR).le
  rw [mul_comm]
  exact ((lt_div_iff₀ hC).mp (hxy.trans hδ)).le

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ]

/-- Uniformize the path continuation and graph tracking estimates. -/
theorem exists_leafBall_upper_block (hf : Continuous f) (hi : Continuous f.symm)
    (hF : Continuous F.symm) (hm : Continuous φ) (hφ : Function.Semiconj φ f F)
    {v : ℝ} (hv : t < v)
    (hcon : ∀ᵐ x ∂μ, ∃ r > (0:ℝ), ∃ C > (0:ℝ), ∀ y ∈ Tube f t r x, ∀ z ∈ Tube f t r x,
      ∀ n : ℕ, dist (f.symm^[n] y) (f.symm^[n] z) ≤ C * dist y z * Real.exp (-v * n))
    (hboundary : ∀ᵐ x ∂μ, ∀ δ > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ y, δ ≤ dist x y →
      Real.exp (-u * n) < dist (f.symm^[n] x) (f.symm^[n] y))
    (hgood : ∀ᵐ x ∂μ, ∃ r > (0:ℝ), ∃ R > (0:ℝ),
      MapsTo φ (Tube f t r x) (Tube F s R (φ x))) :
    ∃ Q : Set X, MeasurableSet Q ∧ 0 < μ Q ∧ ∃ B > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ x ∈ Q, ∀ y ∈ leafBall f t (Real.exp (-u * n)) (f.symm^[n] x),
        dist (φ (f.symm^[n] x)) (φ y) ≤ B * Real.exp (-s * n) := by
  let I := {p : ℚ × ℚ × ℕ × ℕ // 0 < (p.1 : ℝ) ∧ 0 < (p.2.1 : ℝ) ∧ 0 < (p.2.2.1 : ℝ)}
  let Q (p : I) := {x |
    (∀ y ∈ Tube f t p.val.1 x, (p.val.2.1 : ℝ) ≤ dist x y ∨ y ∈ Tube f t (p.val.1/2) x) ∧
    (∀ y ∈ Tube f t p.val.1 x, φ y ∈ Tube F s p.val.2.2.1 (φ x)) ∧
    (∀ n ≥ p.val.2.2.2, ∀ y, (p.val.2.1 : ℝ) ≤ dist x y →
      Real.exp (-u * n) < dist (f.symm^[n] x) (f.symm^[n] y))}
  have hmQ (p : I) : MeasurableSet (Q p) := by
    have hd : IsClosed {z : X × X | (p.val.2.1 : ℝ) ≤ dist z.1 z.2} :=
      isClosed_le continuous_const (continuous_fst.dist continuous_snd)
    have ht := isClosed_tube hi t p.val.1
    simp only [Q, Set.ofPred_and]
    refine (isGδ_fiber_subset ht (hd.union
      (isClosed_tube hi t (p.val.1/2))).isGδ).measurableSet.inter
      ((isGδ_fiber_subset ht ((isClosed_tube hF s p.val.2.2.1).preimage
        (show Continuous (fun z : X × X => (φ z.1,φ z.2)) by fun_prop)).isGδ).measurableSet.inter ?_)
    simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => ?_
    have ho : IsOpen {z : X × X | Real.exp (-u * n) <
        dist (f.symm^[n] z.1) (f.symm^[n] z.2)} :=
      isOpen_lt continuous_const (((hi.iterate n).comp continuous_fst).dist
        ((hi.iterate n).comp continuous_snd))
    rw [← Set.ofPred_forall]
    exact (isGδ_fiber_subset hd ho.isGδ).measurableSet
  have hcover : ∀ᵐ x ∂μ, x ∈ ⋃ p, Q p := by
    filter_upwards [hcon,hboundary,hgood] with x h₁ h₂ h₃
    obtain ⟨r,hr,C,hC,hc⟩ := h₁
    obtain ⟨r',hr',R,hR,hmap⟩ := h₃
    obtain ⟨d,hd,hd'⟩ := exists_rat_btwn (lt_min hr hr')
    obtain ⟨e,he,he'⟩ := exists_rat_btwn (div_pos (half_pos hd) hC)
    obtain ⟨K,hK⟩ := exists_nat_gt R
    obtain ⟨N,hN⟩ := eventually_atTop.mp (h₂ _ he)
    refine mem_iUnion.mpr ⟨⟨(d,e,K,N),hd,he,hR.trans hK⟩,?_,?_,hN⟩
    · intro y hy
      exact or_iff_not_imp_left.mpr fun hh =>
        tube_half_of_contraction hd (lt_min_iff.mp hd').1.le hC hv hc he' y hy (not_le.mp hh)
    · exact fun y hy => tube_mono hK.le (hmap (tube_mono (lt_min_iff.mp hd').2.le hy))
  have hne : μ (⋃ p, Q p) ≠ 0 := by
    intro h
    obtain ⟨_,hh,hh'⟩ := (hcover.and (measure_eq_zero_iff_ae_notMem.mp h)).exists
    exact hh' hh
  obtain ⟨p,hp⟩ := exists_measure_pos_of_not_measure_iUnion_null hne
  refine ⟨Q p,hmQ p,hp,p.val.2.2.1,p.property.2.2,?_⟩
  filter_upwards [eventually_ge_atTop p.val.2.2.2] with n hn x hx y hy
  have hshrink : ∀ z ∈ Tube f t p.val.1 x, dist x z < p.val.2.1 →
      z ∈ Tube f t (p.val.1/2) x :=
    fun z hz h => (hx.1 z hz).resolve_left h.not_ge
  have hz := leafBall_to_tube hf hi p.property.1 hshrink (hx.2.2 n hn) hy
  have hall := hx.2.1 (f^[n] y) hz n
  have hback : Function.Semiconj φ f.symm F.symm := by
    intro z
    apply F.injective
    rw [← hφ, f.apply_symm_apply, F.apply_symm_apply]
  have hcancel : Function.LeftInverse (⇑f.symm) (⇑f) := f.symm_apply_apply
  rw [← hback.iterate_right n x, ← hback.iterate_right n (f^[n] y),hcancel.iterate n y] at hall
  exact hall

end InvariantGraphs
