import TheoremBBridge.ExampleHaarLoss

/-!
# Two smooth examples with different partial entropies

The vertical spectra and the Haar marginals agree. Every cut strictly
between the two vertical rates distinguishes the graphs. The slower
graph loses entropy and the faster graph retains the full base entropy.
-/

open Real MeasureTheory Manifold
open InvariantGraphs InvariantGraphs.ExampleCat InvariantGraphs.ExampleProjective

namespace LedrappierYoung.CatModel
noncomputable section

variable {a b t : ℝ}

/-- The noncritical entropy threshold for the two original smooth skew products. -/
theorem selected_entropy (ha : 1 < a) (hab : a < b) (hb : b < lam) (i : Bool)
    (ht : 0 < t) (hu : t < log lam) (hne : t ≠ log (if i then b else a)) :
    letI : IsProbabilityMeasure (haar.map (sectionMap i (if i then b else a))) :=
      (haar_skew ha hab hb i).probability
    ∃ r : ℝ, HasFastEntropy (haar.map (sectionMap i (if i then b else a)))
      (skewDiffeomorphism ha (ha.trans hab) i).toEquiv t r ∧
      0 ≤ r ∧ r ≤ log lam ∧
      (r = log lam ↔ t < log (if i then b else a)) ∧
      (r < log lam ↔ log (if i then b else a) < t) :=
  graph_fast_entropy (graph_properties ha hab hb i)
    (by cases i; exact ha; exact ha.trans hab)
    (by cases i; exact hab.trans hb; exact hb) ht hu hne

/-- For every cut in the intermediate gap the two graph measures have
different intrinsic fast entropies. -/
theorem entropy_separation (ha : 1 < a) (hab : a < b) (hb : b < lam)
    (h₁ : log a < t) (h₂ : t < log b) :
    letI : IsProbabilityMeasure (haar.map (sectionMap false a)) :=
      (haar_skew ha hab hb false).probability
    letI : IsProbabilityMeasure (haar.map (sectionMap true b)) :=
      (haar_skew ha hab hb true).probability
    HasFastEntropy haar T t (log lam) ∧
    HasFastEntropy (haar.map (sectionMap true b))
      (skewDiffeomorphism ha (ha.trans hab) true).toEquiv t (log lam) ∧
    ∃ r : ℝ, 0 ≤ r ∧ r < log lam ∧ HasFastEntropy (haar.map (sectionMap false a))
      (skewDiffeomorphism ha (ha.trans hab) false).toEquiv t r := by
  have ht := (log_pos ha).trans h₁
  have hu := h₂.trans (log_lt_log (zero_lt_one.trans (ha.trans hab)) hb)
  obtain ⟨r,hr,hr₀,_,_,hr'⟩ := selected_entropy ha hab hb false ht hu h₁.ne'
  obtain ⟨s,hs,_,_,hs',_⟩ := selected_entropy ha hab hb true ht hu h₂.ne
  rw [hs'.mpr h₂] at hs
  exact ⟨haar_fast_entropy ht hu,hs,r,hr₀,hr'.mpr h₁,hr⟩

end
end LedrappierYoung.CatModel
