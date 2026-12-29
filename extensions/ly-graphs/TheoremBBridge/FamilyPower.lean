import TheoremBBridge.FamilySystem

/-!
# Sharp oscillation on every expanding leaf of the Fourier examples

The normalization of the eigenline makes the obstruction at zero
independent of the chosen nonorthogonal Fourier mode. Recurrence
then gives uniform estimates at all centers and at all small scales.
-/

open Set Filter Topology Real Manifold
open scoped ContDiff Manifold
open InvariantGraphs InvariantGraphs.ExampleCat InvariantGraphs.ExampleProjective
open InvariantGraphs.ExampleVertical
open LedrappierYoung.CatModel

namespace LedrappierYoung.Fourier
noncomputable section

variable {c : ℝ}

theorem ratio_mem (d : Data) (hc : 1 < c) (hl : c < d.l) : ratio d c ∈ Ioo 0 1 :=
  ⟨div_pos (log_pos hc) (log_pos d.expanding),
    (div_lt_one (log_pos d.expanding)).mpr (log_lt_log (zero_lt_one.trans hc) hl)⟩

theorem scalarWitness (d : Data) (hc : 1 < c) (hl : c < d.l) :
    ∃ K > (0:ℝ), ∀ x : X, ∀ r : ℝ, 0 < r → r ≤ 1 → ∃ t,
      |t| < r ∧ K * r ^ ratio d c ≤ |value d c (orbit d.v t x) - value d c x| := by
  obtain ⟨δ,h⟩ := ScalarExample.graph_witness hc hl (base_orbit d) (base_zero d.A)
    (forcing_wave d) (show orbit d.v 0 0 = 0 by simp [orbit]) π
  exact scalar_lower hc hl (base_orbit d) (val_invariant d hc) (forcing_lip d)
    (continuous_shift d.v) (continuous_value d hc) pi_pos.le (δ := δ) ⟨0,h⟩
    (orbit_add d.v) (Fourier.dense_orbit d)

theorem patch (d : Data) (i : Bool) (hc : 1 < c) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ x y,
      |value d c x - value d c y| ≤ B * dist (lift d i c x) (lift d i c y) ∧
      dist (lift d i c x) (lift d i c y) ≤ max (dist x y) (B * |value d c x - value d c y|) := by
  obtain ⟨B,hB,h⟩ := compact_patch
    (isCompact_range ((continuous_axis i).comp (continuous_value d hc)))
  refine ⟨B,hB,fun x y => ?_⟩
  obtain ⟨h₁,h₂⟩ := h _ ⟨_,mem_range_self x,rfl⟩ _ ⟨_,mem_range_self y,rfl⟩
  simp only [Function.comp_apply,coords_embed,dist_axis] at h₁ h₂
  simp only [lift,Prod.dist_eq]
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (zero_le_one.trans hB)),
    max_le_max le_rfl h₂⟩

def osc (d : Data) (g : X → X × Plane) (x : X) (r : ℝ) :=
  ⨆ t : {t : ℝ // |t| < r}, dist (g (orbit d.v t x)) (g x)

theorem power_bounds (d : Data) (i : Bool) (hc : 1 < c) (hl : c < d.l) :
    ∃ K C : ℝ, 0 < K ∧ 0 < C ∧ ∀ x : X, ∀ r : ℝ, 0 < r → r ≤ 1 →
      K * r ^ ratio d c ≤ osc d (lift d i c) x r ∧
        osc d (lift d i c) x r ≤ C * r ^ ratio d c := by
  obtain ⟨K,hK,hlo⟩ := scalarWitness d hc hl
  obtain ⟨C,hC,hhi⟩ := ScalarExample.graph_holder hc hl (base_orbit d)
    (forcing_bound d.k) (forcing_lip d) pi_pos.le
  obtain ⟨B,hB,hg⟩ := patch d i hc
  obtain ⟨L,hL,hv⟩ := orbit_bound d.v
  obtain ⟨hp,h1⟩ := ratio_mem d hc hl
  have hB' := zero_lt_one.trans_le hB
  refine ⟨K/B,max L (B*C),div_pos hK hB',lt_max_of_lt_left hL,fun x r hr hr' => ?_⟩
  let u := fun t : {t : ℝ // |t| < r} => dist (lift d i c (orbit d.v t x)) (lift d i c x)
  have hu (t : {t : ℝ // |t| < r}) : u t ≤ max L (B*C) * r ^ ratio d c := by
    have h := t.property.le
    refine (hg _ _).2.trans (max_le ?_ ?_)
    · have hle : r ≤ r ^ ratio d c := by
        simpa using Real.rpow_le_rpow_of_exponent_ge hr hr' h1.le
      exact (hv t x).trans (mul_le_mul (le_max_left _ _) (h.trans hle)
        (abs_nonneg _) (lt_max_of_lt_left hL).le)
    · refine (mul_le_mul_of_nonneg_left (hhi t x) hB'.le).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul (le_max_right _ _) (rpow_le_rpow (abs_nonneg _) h hp.le)
        (by positivity) (lt_max_of_lt_left hL).le
  obtain ⟨t,ht,h⟩ := hlo x r hr hr'
  let v : {t : ℝ // |t| < r} := ⟨t,ht⟩
  let : Nonempty {t : ℝ // |t| < r} := ⟨v⟩
  have hbd : BddAbove (range u) := ⟨_,forall_mem_range.mpr hu⟩
  refine ⟨?_,ciSup_le hu⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ hB',mul_comm (osc d _ x r)]
  exact h.trans ((hg _ _).1.trans (mul_le_mul_of_nonneg_left (le_ciSup hbd v) hB'.le))

theorem limit (d : Data) (i : Bool) (hc : 1 < c) (hl : c < d.l) (x : X) :
    Tendsto (fun r => log (osc d (lift d i c) x r) / log r) (𝓝[>] 0) (𝓝 (ratio d c)) := by
  obtain ⟨_,_,hK,hC,h⟩ := power_bounds d i hc hl
  exact log_limit_of_power_sandwich hK hC (h x)

end
end LedrappierYoung.Fourier
