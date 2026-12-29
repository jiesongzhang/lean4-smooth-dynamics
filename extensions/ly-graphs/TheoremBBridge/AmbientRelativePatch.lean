import TheoremBBridge.AmbientRelativeTest

/-!
# From a local estimate at selected times to a relative test
-/

open MeasureTheory Filter Metric Set ErgodicTheory.Multifractal
open SmoothDynamics.GrowthTransport SmoothDynamics.LocalDimension
open SmoothDynamics.ConditionalPlaques SmoothDynamics.ConditionalTower
open SmoothDynamics.Subordinate SmoothDynamicsErgodic LedrappierYoung
open scoped Topology ENNReal NNReal

namespace InvariantGraphs.TwoSided.Counting


section

variable {X : Type} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {T : X ≃ X} {p : Block X} {S E : Set X} {A B : Label X}
    {a b s χ d e : ℝ} {L J : ℝ≥0}

private theorem match_vertical (hl : LipschitzWith L T) {m n : ℕ}
    {u v B : ℝ} (hu : 0 < u) (hv : 0 < v) (huv : u*v ≤ 1/2)
    (hχ : χ ≤ s) (hw : ∀ x ∈ S, ∀ y, Names T p.read n x y →
      dist (T^[m] x) (T^[m] y) ≤ v * dist x y + scale (-s) n)
    {y z : X} (he : dist z y ≤ B * (2 * scale (-χ) n) + u * dist (T^[m] z) (T^[m] y))
    (h : Match S (scale (-χ) n)
      (Names T p.read n) y z) :
    dist z y < (4*B+2*u*(2*v+1+2*(L:ℝ)^m)+1) * scale (-χ) n := by
  obtain ⟨x, hx, hxy, x', _, hxz, hn⟩ := h
  have hscale : scale (-s) n ≤ scale (-χ) n :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (neg_le_neg hχ) (Nat.cast_nonneg _))
  have h₁ := (hl.iterate m).dist_le_mul_of_le hxy.le
  have h₂ := (hl.iterate m).dist_le_mul_of_le hxz.le
  rw [NNReal.coe_pow] at h₁ h₂
  have h₃ := hw x hx x' hn
  rw [dist_comm (T^[m] x) (T^[m] x')] at h₃
  rw [dist_comm (T^[m] x') (T^[m] z)] at h₂
  have h₄ : dist x x' ≤ dist z y + 2 * scale (-χ) n := by
    linarith only [dist_triangle_right x x' y, dist_triangle x' z y, hxy, hxz]
  have h₅ : dist (T^[m] z) (T^[m] y) ≤
      v * dist z y + (2*v+1+2*(L:ℝ)^m) * scale (-χ) n := by
    linarith only [dist_triangle (T^[m] z) (T^[m] x') (T^[m] y),
      dist_triangle (T^[m] x') (T^[m] x) (T^[m] y), h₁, h₂, h₃,
      mul_le_mul_of_nonneg_left h₄ hv.le, hscale]
  linarith only [he, mul_le_mul_of_nonneg_left h₅ hu.le,
    mul_le_mul_of_nonneg_right huv (dist_nonneg (x := z) (y := y)), scale_pos (-χ) n]


end


local notation "V(" m ")" => EuclideanSpace ℝ (Fin m)

variable {Y X : Type} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {ν : Measure Y} {μ : Measure X} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {F : Y ≃ Y} {T : X ≃ X} {π : Y → X} {C χ ψ d e a b u v : ℝ}
    {L J K : ℝ≥0} {S : Set Y} {E : Set X} {m : ℕ}
    {p q : Block X} {P Q : Block Y} {f : Y → V(m)}


def RelativePatch (π : Y → X) (ν : Measure Y) (F : Y ≃ Y) (m : ℕ) : Prop :=
  ∃ a > 0, ∀ S : Set Y, MeasurableSet S → 0 < ν S →
    ∃ᶠ l : ℕ in atTop, ∃ (O : Set Y) (f : Y → V(m)) (C : ℝ),
      MeasurableSet O ∧ 0 < ν (S ∩ O) ∧ Measurable f ∧ (∀ y ∈ O, ‖f y‖ ≤ 4) ∧ 0 < C ∧
      ∀ x ∈ O, ∀ y ∈ O,
        dist x y ≤ C * (dist (f x) (f y) + dist (π x) (π y)) + scale (-a) l *
          max (dist (F^[l] x) (F^[l] y)) (dist (F.symm^[l] x) (F.symm^[l] y))

omit [CompactSpace X] [BorelSpace X] [CompactSpace Y] [BorelSpace Y] [MeasurableSpace X]
    [IsProbabilityMeasure ν] in
theorem RelativePatch.test (H : RelativePatch π ν F m)
    (G : ∀ b > 0, WordGrowth ν F b) (G' : ∀ b > 0, WordGrowth ν F.symm b)
    (hl : LipschitzWith L F) (hj : LipschitzWith J F.symm)
    (hS : MeasurableSet S) (hpos : 0 < ν S) {s₀ : ℝ} (hs₀ : 0 < s₀) :
    ∃ (D : Set Y) (P Q : Block Y) (f : Y → V(m)) (χ C : ℝ),
      D ⊆ S ∧ MeasurableSet D ∧ 0 < ν D ∧ Measurable f ∧ (∀ x ∈ D, ‖f x‖ ≤ 4) ∧
      0 < χ ∧ χ ≤ s₀ ∧ 0 < C ∧ RelativeTest π F D P Q f χ C := by
  obtain ⟨a,ha,hchart⟩ := H
  let b := a/2
  have hb : 0 < b := half_pos ha
  obtain ⟨P, U, c, s, hUS, hU, hu, hc, hs, hP⟩ := G b hb S hS hpos
  obtain ⟨Q, V, c', t, hVU, hV, hv, hc', ht', hQ⟩ := G' b hb U hU hu
  let χ := min (min s t) s₀
  let c₀ := max c c'
  have hc₀ : 0 < c₀ := hc.trans_le (le_max_left _ _)
  obtain ⟨l,⟨O,f,B,hO,ho,hf,hf',hB,hbound⟩,hl'⟩ := ((hchart V hV hv).and_eventually
    (eventually_mul_scale_lt (show 0 < 2*c₀ by positivity) (sub_neg.mpr (half_lt_self ha)))).exists
  let u := scale (-a) l
  let v := c₀ * scale b l
  have hu' : 0 < u := scale_pos _ _
  have hv' : 0 < v := mul_pos hc₀ (scale_pos _ _)
  have huv : u*v ≤ 1/2 := by
    have h₁ : scale (b-a) l = scale b l * scale (-a) l := by
      rw [scale, scale, scale, ← Real.exp_add, mul_sub, mul_neg, sub_eq_add_neg]
    rw [h₁, show scale 0 l = 1 by simp [scale]] at hl'
    unfold u v
    linarith only [hl']
  let C (N : ℝ≥0) := 4*(2*B)+2*u*(2*v+1+2*(N:ℝ)^l)+1
  refine ⟨V ∩ O,P,Q,f,χ,max (C L) (C J),inter_subset_left.trans (hVU.trans hUS),hV.inter hO,
    ho,hf,fun x hx => hf' _ hx.2,lt_min (lt_min hs ht') hs₀,min_le_right _ _,
    lt_max_of_lt_left (by unfold C; positivity),?_⟩
  filter_upwards [hP l,hQ l] with n hn hn' x hx y hy h₁ h₂ he hp
  let d₁ := dist (F^[l] y) (F^[l] x)
  let d₂ := dist (F.symm^[l] y) (F.symm^[l] x)
  have hle : dist y x ≤ (2*B) * (2 * scale (-χ) n) + u * max d₁ d₂ := by
    refine (hbound y hy.2 x hx.2).trans (add_le_add ?_ le_rfl)
    linarith only [mul_le_mul_of_nonneg_left (add_le_add he.le hp.le) hB.le]
  rcases max_choice d₁ d₂ with hd | hd
  · rw [hd] at hle
    refine lt_of_lt_of_le (match_vertical hl hu' hv' huv
      ((min_le_left _ s₀).trans (min_le_left s t)) ?_ hle h₁)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (scale_pos _ _).le)
    intro w hw w' he'
    exact (hn w (hVU hw.1) w' he').trans (add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_max_left _ _) (scale_pos _ _).le) dist_nonneg) le_rfl)
  · rw [hd] at hle
    refine lt_of_lt_of_le (match_vertical hj hu' hv' huv
      ((min_le_left _ s₀).trans (min_le_right s t)) ?_ hle h₂)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (scale_pos _ _).le)
    intro w hw w' he'
    exact (hn' w hw.1 w' he').trans (add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_max_right _ _) (scale_pos _ _).le) dist_nonneg) le_rfl)

omit [CompactSpace X] [BorelSpace X] [CompactSpace Y] [BorelSpace Y] [MeasurableSpace X] in
theorem RelativeTest.subset (H : RelativeTest π F S P Q f χ C) {D : Set Y} (h : D ⊆ S) :
    RelativeTest π F D P Q f χ C := by
  filter_upwards [H] with n hn x hx y hy h₁ h₂
  obtain ⟨u,hu,hu',v,hv,hv'⟩ := h₁
  obtain ⟨z,hz,hz',w,hw,hw'⟩ := h₂
  exact hn x (h hx) y (h hy) ⟨u,h hu,hu',v,h hv,hv'⟩ ⟨z,h hz,hz',w,h hw,hw'⟩

end InvariantGraphs.TwoSided.Counting
