import TheoremBBridge.ExampleHaarLeaf
import SmoothDynamics.ConditionalTower

/-!
# Length on an atom of a measurable label

Starting at a point of the torus, follow its expanding line and retain
the parameters that give the same label. Transporting ordinary length
gives a measure independent of the choice of origin within that atom
whenever the atom lies in one expanding line.
-/

open Filter Set MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace InvariantGraphs.ExampleCat
noncomputable section

theorem continuous_line : Continuous (fun z : X × ℝ => E z.2 z.1) := by
  have h : Continuous (fun u : ℝ => (u : UnitAddCircle)) := AddCircle.continuous_mk' 1
  exact ((continuous_fst.comp continuous_fst).add
    (h.comp (continuous_snd.div_const 2))).prodMk
    ((continuous_snd.comp continuous_fst).add
      (h.comp ((continuous_const.mul continuous_snd).div_const 2)))

theorem line_preserves (u : ℝ) : MeasurePreserving (E u) haar haar := by
  have h : (E u 0 + ·) = E u := by
    funext x
    ext <;> simp [E,add_comm]
  exact h ▸ measurePreserving_add_left haar (E u 0)

namespace LeafLength

variable {Y : Type} {a : X → Y}

/-- The part of a line in the atom through its origin, tested against a set. -/
def window (a : X → Y) (x : X) (s : Set X) : Set ℝ :=
  {u | E u x ∈ s ∧ a (E u x) = a x}

def slice (a : X → Y) (x : X) : Measure X :=
  (volume.restrict {u : ℝ | a (E u x) = a x}).map (fun u => E u x)

def len (a : X → Y) (x : X) : ℝ≥0∞ := slice a x univ

variable [mY : MeasurableSpace Y] [MeasurableEq Y]

omit mY [MeasurableEq Y] in
theorem slice_apply (x : X) {s : Set X} (hs : MeasurableSet s) :
    slice a x s = volume (window a x s) := by
  rw [slice,Measure.map_apply (continuous_orbit x).measurable hs,Measure.restrict_apply
    ((continuous_orbit x).measurable hs)]
  rfl

omit mY [MeasurableEq Y] in
theorem len_eq (a : X → Y) (x : X) : len a x = volume {u : ℝ | a (E u x) = a x} := by
  simp [len,slice_apply _ MeasurableSet.univ,window]

theorem measurable_window (ha : Measurable a) (x : X) {s : Set X} (hs : MeasurableSet s) :
    MeasurableSet (window a x s) :=
  ((continuous_orbit x).measurable hs).inter
    (measurableSet_eq_fun (ha.comp (continuous_orbit x).measurable) measurable_const)

theorem measurable_window_pair (ha : Measurable a) {s : Set X} (hs : MeasurableSet s) :
    MeasurableSet {z : X × ℝ | z.2 ∈ window a z.1 s} :=
  (continuous_line.measurable hs).inter
    (measurableSet_eq_fun (ha.comp continuous_line.measurable) (ha.comp measurable_fst))

theorem measurable_slice (ha : Measurable a) {s : Set X} (hs : MeasurableSet s) :
    Measurable (fun x => slice a x s) := by
  simp only [slice_apply _ hs]
  exact measurable_measure_prodMk_left (measurable_window_pair ha hs)

theorem measurable_len (ha : Measurable a) : Measurable (len a) :=
  measurable_slice ha MeasurableSet.univ

theorem slice_translate (ha : Measurable a) {x : X} {v : ℝ} (hv : a (E v x) = a x) :
    slice a (E v x) = slice a x := by
  ext s hs
  have hw : window a (E v x) s = (· + v) ⁻¹' window a x s := by
    ext u
    simp only [window,mem_ofPred_eq,mem_preimage,E_add,hv]
  rw [slice_apply _ hs, slice_apply _ hs, hw]
  exact (measurePreserving_add_right volume v).measure_preimage
    (measurable_window ha x hs).nullMeasurableSet

/-- Normalize the length along each atom. Atoms of zero or infinite length
are assigned the zero measure. -/
def normalized (ha : Measurable a) : Kernel X X :=
  ⟨fun x => (len a x)⁻¹ • slice a x, by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [smul_apply,smul_eq_mul]
    exact (measurable_len ha).inv.mul (measurable_slice ha hs)⟩

theorem normalized_apply (ha : Measurable a) (x : X) (s : Set X) :
    normalized ha x s = (len a x)⁻¹ * slice a x s := rfl

instance (ha : Measurable a) : IsFiniteKernel (normalized ha) := by
  refine ⟨1, ENNReal.one_lt_top, fun x => ?_⟩
  exact ENNReal.inv_mul_le_one (len a x)

theorem normalized_translate (ha : Measurable a) {x : X} {v : ℝ}
    (hv : a (E v x) = a x) : normalized ha (E v x) = normalized ha x := by
  ext s
  simp only [normalized_apply,len,slice_translate ha hv]

end LeafLength
end
end InvariantGraphs.ExampleCat
