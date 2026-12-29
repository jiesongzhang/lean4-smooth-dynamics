import TheoremBBridge.ExampleExact
import TheoremBBridge.ExampleBoundary

/-!
# The two values of the intrinsic entropy

At the selected rate the closed-tube definition of subordination is
incompatible with strict fast tracking. Elsewhere in the expanding
gap, the two values completely determine the graph measure dimension.
-/

open Filter Real Set MeasureTheory
open scoped Topology ENNReal NNReal
open InvariantGraphs InvariantGraphs.ExampleCat InvariantGraphs.ExampleProjective
open RenormalisationCLT.Pesin

namespace LedrappierYoung.CatModel
noncomputable section

variable {a b c t τ r : ℝ} {i : Bool} {F : X × Plane ≃ₜ X × Plane}

theorem entropy_law (h : GraphProperties F (sectionMap i c) a b c)
    (hc : 1 < c) (hl : c < lam) :
    letI := (haar_graph h).probability
    ∃ r : ℝ, 0 ≤ r ∧ r < log lam ∧
      (∀ t : ℝ, 0 < t → t < log lam → ∀ v : ℝ,
        HasFastEntropy (haar.map (sectionMap i c)) F.toEquiv t v ↔
          (t < log c ∧ v = log lam) ∨ (log c < t ∧ v = r)) ∧
      InvariantGraphs.LedrappierYoung.Exact (haar.map (sectionMap i c))
        (2 + (1 / log c - 1 / log lam) * (log lam - r)) := by
  let : IsProbabilityMeasure (haar.map (sectionMap i c)) := (haar_graph h).probability
  obtain ⟨τ,hτ,hτ'⟩ := exists_between (log_lt_log (zero_lt_one.trans hc) hl)
  obtain ⟨r,hr,hr₀,_,_,hr'⟩ := graph_fast_entropy h hc hl ((log_pos hc).trans hτ) hτ' hτ.ne'
  have hr₁ := hr'.mpr hτ
  refine ⟨r,hr₀,hr₁,?_,graph_exact h hc hl hτ hτ' hr hr₀ hr₁⟩
  intro t ht hu v
  rcases lt_trichotomy t (log c) with hs | rfl | hs
  · obtain ⟨w,hw,_,_,he,_⟩ := graph_fast_entropy h hc hl ht hu hs.ne
    have hfull := he.mpr hs
    rw [hfull] at hw
    simp only [hs,hs.not_gt,true_and,false_and,or_false]
    exact ⟨fun h' => h'.unique hw,fun h' => h'.symm ▸ hw⟩
  · simp only [lt_self_iff_false,false_and,or_self,iff_false]
    exact not_hasFastEntropy_boundary h hc hl v
  · have hstep : HasFastEntropy (haar.map (sectionMap i c)) F.toEquiv t r := by
      rcases le_total τ t with hle|hle
      · exact graph_raise h hc hl hτ.le hle hu hr
      obtain ⟨w,hw,_⟩ := graph_fast_entropy h hc hl ht hu hs.ne'
      have he := hr.unique (graph_raise h hc hl hs.le hle hτ' hw)
      exact he.symm ▸ hw
    simp only [hs,hs.not_gt,false_and,true_and,false_or]
    exact ⟨fun h' => h'.unique hstep,fun h' => h'.symm ▸ hstep⟩

end
end LedrappierYoung.CatModel
