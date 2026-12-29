import TheoremBBridge.FamilyHolderLinear
import TheoremBBridge.FamilyTorus

/-!
# Forward estimates in the torus metric

Choose shortest real representatives of both coordinate displacements.
The forward displacement is represented by the same linear iterate
on the cover, even when this representative is no longer shortest.
We control each Fourier forcing by the norm of that iterate.
-/

open Real InvariantGraphs.ExampleCat

namespace LedrappierYoung.Fourier

noncomputable section

private theorem shortest (x y : UnitAddCircle) :
    ∃ a : ℝ, x = y + (a : UnitAddCircle) ∧ ‖a‖ = dist x y := by
  obtain ⟨w,hw⟩ := QuotientAddGroup.mk_surjective (x - y)
  change (w : UnitAddCircle) = x - y at hw
  have hz : (((round w : ℤ) : ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff _).mpr ⟨round w,by rw [zsmul_eq_mul,mul_one]⟩
  exact ⟨w-round w,by rw [AddCircle.coe_sub,hz,sub_zero,hw,add_sub_cancel],
    by rw [dist_eq_norm,← hw,UnitAddCircle.norm_eq,Real.norm_eq_abs]⟩

theorem shortest_displacement (x y : X) :
    ∃ v : Vec, x = orbit v 1 y ∧ ‖v‖ ≤ dist x y := by
  obtain ⟨a,ha,ha'⟩ := shortest x.1 y.1
  obtain ⟨b,hb,hb'⟩ := shortest x.2 y.2
  refine ⟨![a,b],?_,?_⟩
  · apply Prod.ext <;> simp only [orbit,mul_one]
    · exact ha
    · exact hb
  refine (pi_norm_le_iff_of_nonneg dist_nonneg).mpr fun i => ?_
  fin_cases i
  · exact ha'.trans_le (le_max_left _ _)
  · exact hb'.trans_le (le_max_right _ _)

theorem base_displacement (A : ToralGL) (v : Vec) (x : X) :
    base A (orbit v 1 x) = orbit (onCover A v) 1 (base A x) :=
  Prod.ext (phase_orbit (A.val 0) v 1 x) (phase_orbit (A.val 1) v 1 x)

theorem base_iterate_displacement (A : ToralGL) (n : ℕ) (v : Vec) (x : X) :
    (base A)^[n] (orbit v 1 x) =
      orbit ((onCover A)^[n] v) 1 ((base A)^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,base_displacement,
      Function.iterate_succ_apply',Function.iterate_succ_apply']

private theorem orbit_unit_dist (v : Vec) (x : X) : dist (orbit v 1 x) x ≤ ‖v‖ := by
  have h (i : Fin 2) : ‖(v i : UnitAddCircle)‖ ≤ ‖v‖ :=
    (show ‖(v i : UnitAddCircle)‖ ≤ ‖v i‖ from QuotientAddGroup.norm_mk_le_norm).trans
      (norm_le_pi_norm v i)
  rw [Prod.dist_eq,dist_eq_norm,dist_eq_norm]
  simp only [orbit,mul_one,add_sub_cancel_left]
  exact max_le (h 0) (h 1)

/-- Uniform growth for arbitrary pairs on the torus. -/
theorem base_growth (d : Data) :
    ∃ B : ℝ, 0 < B ∧ ∀ (x y : X) (n : ℕ),
      dist ((base d.A)^[n] x) ((base d.A)^[n] y) ≤ B * (d.l ^ n * dist x y) := by
  obtain ⟨B,hB,h⟩ := onCover_growth d
  refine ⟨B,hB,fun x y n => ?_⟩
  obtain ⟨v,he,hv⟩ := shortest_displacement x y
  rw [he,base_iterate_displacement]
  rw [he] at hv
  exact (orbit_unit_dist _ _).trans ((h n v).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hv (pow_pos (zero_lt_one.trans d.expanding) n).le) hB.le))

private theorem frequency_bound (k : Mode) (v : Vec) :
    |frequency k v| ≤ (1 + (|(k 0 : ℝ)| + |(k 1 : ℝ)|)) * ‖v‖ := by
  have h (i : Fin 2) : |v i| ≤ ‖v‖ := (Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm v i)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,add_mul,one_mul,add_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_left (h 0) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (h 1) (abs_nonneg _))).trans (le_add_of_nonneg_left (norm_nonneg _))

theorem forcing_global_lip (k : Mode) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : X, |forcing k x - forcing k y| ≤ C * dist x y := by
  let B := 1 + (|(k 0 : ℝ)| + |(k 1 : ℝ)|)
  have hB : 0 < B := by unfold B; positivity
  refine ⟨π * 2 * B,by positivity,fun x y => ?_⟩
  obtain ⟨v,he,hv⟩ := shortest_displacement x y
  have ht : |forcing k x - forcing k y| ≤ π * |2 * frequency k v| := by
    have h := lip (2 * frequency k v) (phase k y,0)
    change |period.lift (phase k y + (((2 * frequency k v)/2 : ℝ) : UnitAddCircle)) -
      period.lift (phase k y)| ≤ _ at h
    unfold forcing
    rw [he,phase_orbit,mul_one]
    rwa [show 2 * frequency k v / 2 = frequency k v by ring] at h
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),← mul_assoc] at ht
  rw [mul_assoc (π * 2)]
  exact ht.trans (mul_le_mul_of_nonneg_left ((frequency_bound k v).trans
      (mul_le_mul_of_nonneg_left hv hB.le)) (by positivity))

theorem forcing_iterate_bound (d : Data) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x y : X) (n : ℕ),
      |forcing d.k ((base d.A)^[n] x) - forcing d.k ((base d.A)^[n] y)| ≤
        C * (d.l ^ n * dist x y) := by
  obtain ⟨B,hB,h⟩ := base_growth d
  obtain ⟨C,hC,hf⟩ := forcing_global_lip d.k
  refine ⟨C * B,mul_pos hC hB,fun x y n => ?_⟩
  rw [mul_assoc]
  exact (hf _ _).trans (mul_le_mul_of_nonneg_left (h x y n) hC.le)

end
end LedrappierYoung.Fourier
