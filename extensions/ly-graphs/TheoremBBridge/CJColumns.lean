import TheoremBBridge.CJField

/-!
# The three column derivatives determine the jet of a varying action

For each column the derivative along the center is continuous on the
compact base. Expanding the input vector gives the full product rule
without requiring a choice of local coordinates in the space of operators.
-/

open Filter Set
open scoped Topology

namespace LedrappierYoung.StrongArc.Cone.CenterJet

noncomputable section

variable {X : Type} [TopologicalSpace X] {p : X → Coeff} {π : Coeff → X}
    {D : X → Coeff →L[ℝ] Coeff}

def Columns (π : Coeff → X) (p : X → Coeff) (D : X → Coeff →L[ℝ] Coeff) : Prop :=
  ∀ i : Fin 3, Continuous (fun x => D x (Pi.single i 1)) ∧
    ∃ d : X → Coeff, Continuous d ∧ Along π p (fun x => D x (Pi.single i 1)) d

private theorem expansion (D : Coeff →L[ℝ] Coeff) (v : Coeff) :
    D v = ∑ i, v i • D (Pi.single i 1) := by
  conv_lhs => rw [pi_eq_sum_univ' v]
  rw [map_sum]
  simp only [map_smul]

theorem Columns.continuous (H : Columns π p D) :
    Continuous (fun z : X × Coeff => D z.1 z.2) := by
  rw [show (fun z : X × Coeff => D z.1 z.2) =
      (fun z : X × Coeff => ∑ i, z.2 i • D z.1 (Pi.single i 1)) from funext fun _ => expansion _ _]
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_snd).smul ((H i).1.comp continuous_fst)

theorem Columns.variation (H : Columns π p D) :
    ∃ J : X → Coeff → Coeff, Continuous (fun z : X × Coeff => J z.1 z.2) ∧
      ∀ {u w : X → Coeff}, Along π p u w →
        Along π p (fun x => D x (u x)) (fun x => J x (u x) + D x (w x)) := by
  choose d hd hd' using fun i => (H i).2
  let J (x : X) (v : Coeff) := ∑ i, v i • d i x
  refine ⟨J,?_,?_⟩
  · exact continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_snd).smul ((hd i).comp continuous_fst)
  intro u w h
  have ht (i) := (h.coord i).smul (hd' i)
  have he (x) : D x (u x) = ∑ i, u x i • D x (Pi.single i 1) := expansion _ _
  have he' (x) : J x (u x) + D x (w x) =
      ∑ i, (u x i • d i x + w x i • D x (Pi.single i 1)) := by
    rw [expansion (D x) (w x),Finset.sum_add_distrib]
  simp only [he,he',Fin.sum_univ_three]
  exact ((ht 0).add (ht 1)).add (ht 2)

end
end LedrappierYoung.StrongArc.Cone.CenterJet
