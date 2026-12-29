import TheoremBBridge.ExampleLaw
import TheoremBBridge.ExampleUpperHausdorff
import TheoremBBridge.ExampleFrostman

/-!
# Entropy threshold and exact dimension in the cat example

The dimension of the full graph lies between the exact dimension of its
Haar lift and the box dimension. Equality of these endpoints is equivalent
to the high-cut entropy attaining its lower bound.
-/

open Filter Real Set MeasureTheory
open scoped Topology ENNReal NNReal
open InvariantGraphs InvariantGraphs.ExampleCat InvariantGraphs.ExampleProjective
open RenormalisationCLT.Pesin

namespace LedrappierYoung.CatModel
noncomputable section

variable {a b c t τ r : ℝ} {i : Bool} {F : X × Plane ≃ₜ X × Plane}

open SmoothDynamics.GraphDimension SmoothDynamics.GraphPacking

def liftDim (c r : ℝ) := 2 + (1 / log c - 1 / log lam) * (log lam - r)

private theorem top_identity (hc : 1 < c) :
    3 - exponent c = 2 + (1 / log c - 1 / log lam) * log c := by
  have hp := log_pos hc
  have hq := log_pos one_lt_lam
  unfold exponent
  field_simp
  ring

theorem sharp_entropy (h : GraphProperties F (sectionMap i c) a b c)
    (hc : 1 < c) (hl : c < lam) :
    letI := (haar_graph h).probability
    ∃ r : ℝ, log lam - log c ≤ r ∧ r < log lam ∧
      (∀ t : ℝ, 0 < t → t < log lam → ∀ v : ℝ,
        HasFastEntropy (haar.map (sectionMap i c)) F.toEquiv t v ↔
          (t < log c ∧ v = log lam) ∨ (log c < t ∧ v = r)) ∧
      InvariantGraphs.LedrappierYoung.Exact (haar.map (sectionMap i c)) (liftDim c r) ∧
      2 < liftDim c r ∧
      ENNReal.ofReal (liftDim c r) ≤ dimH (range (sectionMap i c)) ∧
      dimH (range (sectionMap i c)) ≤ ENNReal.ofReal (3 - exponent c) ∧
      (liftDim c r = 3 - exponent c ↔ r = log lam - log c) := by
  let : IsProbabilityMeasure (haar.map (sectionMap i c)) := (haar_graph h).probability
  obtain ⟨r,_,hr',hr,hx⟩ := entropy_law h hc hl
  obtain ⟨τ,hτ,hτ'⟩ := exists_between (log_lt_log (zero_lt_one.trans hc) hl)
  have hh := (hr τ ((log_pos hc).trans hτ) hτ' r).mpr (Or.inr ⟨hτ,rfl⟩)
  have hd : ENNReal.ofReal (liftDim c r) ≤ dimH (range (sectionMap i c)) := by
    apply (selected_gain h hc hl hτ hτ' hh hr').trans
    simpa only [image_univ] using lowerHD_map_le_dimH_image h.continuous.measurable.aemeasurable
      (show 0 < haar univ by simp)
  have hu := graph_dimH_le h hc hl
  have hle := (ENNReal.ofReal_le_ofReal_iff (by
    linarith [(exponent_mem hc hl).2] : 0 ≤ 3 - exponent c)).mp (hd.trans hu)
  have hpos : 0 < 1 / log c - 1 / log lam :=
    sub_pos.mpr (one_div_lt_one_div_of_lt (log_pos hc) (hτ.trans hτ'))
  have hlo : log lam - log c ≤ r := by
    rw [top_identity hc,liftDim,add_le_add_iff_left] at hle
    have hv := le_of_mul_le_mul_left hle hpos
    linarith
  refine ⟨r,hlo,hr',hr,hx,lt_add_of_pos_right _ (mul_pos hpos (sub_pos.mpr hr')),hd,hu,?_⟩
  rw [top_identity hc,liftDim,add_right_inj,mul_right_inj' hpos.ne']
  constructor <;> intro he <;> linarith

end
end LedrappierYoung.CatModel
