module

public import Billiards.Curvature
public import Billiards.Parametrization

/-! # From the smooth implicit equation to a positively curved oval -/

@[expose] public section
noncomputable section
namespace Billiards
open Polar Rounding Entropy Optics
open scoped ContDiff InnerProductSpace

theorem Rounding.RegularOval.parametrize {O : Oval Plane} (h : RegularOval O) :
    ∃ γ : ℝ → Plane, Parametrizes O γ ∧ ∀ t, 0 < curvature γ O.normal t := by
  obtain ⟨γ,hγ⟩ := parametrization standardFrame_full h
  obtain ⟨F,hp,h₀,_,he,_,hn⟩ := h
  have hb (t : ℝ) : γ t ∈ frontier O.body := hγ.image ▸ Set.mem_range_self t
  have hf : ∀ t, F (γ t) = 1 := fun t ↦ (he _).mp (hb t)
  refine ⟨γ,hγ,?_⟩
  intro t
  rw [curvature,hn _ (hb t)]
  exact div_pos (neg_pos.mpr (hp.normal_acceleration h₀ hγ.smooth hf (hγ.immersion t)))
    (sq_pos_of_pos (norm_pos_iff.mpr (hγ.immersion t)))

end Billiards
