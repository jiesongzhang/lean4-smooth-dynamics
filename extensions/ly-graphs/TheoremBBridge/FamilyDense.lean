import TheoremBBridge.FamilyData

/-!
# The expanding line of an integral toral automorphism

The inverse matrix preserves the integer lattice and contracts the chosen
eigenline. A nonzero period would produce nonzero lattice points arbitrarily
close to zero. This excludes rational slopes and gives density on the torus
by the irrational rotation of a vertical transversal.
-/

open Set Filter Topology Real
open InvariantGraphs.ExampleCat

namespace LedrappierYoung.Fourier
noncomputable section

theorem continuous_orbit (v : Vec) (x : X) : Continuous (fun t => orbit v t x) := by
  have h : Continuous (fun t : ℝ => (t : UnitAddCircle)) := AddCircle.continuous_mk' 1
  exact (continuous_const.add (h.comp (continuous_const.mul continuous_id))).prodMk
    (continuous_const.add (h.comp (continuous_const.mul continuous_id)))

theorem continuous_shift (v : Vec) (t : ℝ) : Continuous (orbit v t) :=
  (continuous_fst.add continuous_const).prodMk (continuous_snd.add continuous_const)

@[simp] theorem orbit_zero (v : Vec) (x : X) : orbit v 0 x = x := by
  simp [orbit]

theorem orbit_add (v : Vec) (s t : ℝ) (x : X) :
    orbit v s (orbit v t x) = orbit v (s+t) x := by
  apply Prod.ext <;> simp only [orbit,add_assoc,← AddCircle.coe_add] <;> congr 2 <;> ring

theorem orbit_bound (v : Vec) :
    ∃ K : ℝ, 0 < K ∧ ∀ t x, dist (orbit v t x) x ≤ K * |t| := by
  refine ⟨1 + (|v 0| + |v 1|),by positivity,fun t x => ?_⟩
  have hd (w : ℝ) : ‖(w : UnitAddCircle)‖ ≤ |w| := by
    rw [← Real.norm_eq_abs]
    exact QuotientAddGroup.norm_mk_le_norm
  rw [Prod.dist_eq,dist_eq_norm,dist_eq_norm]
  simp only [orbit,add_sub_cancel_left]
  refine max_le ((hd _).trans ?_) ((hd _).trans ?_)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (by linarith [abs_nonneg (v 1)]) (abs_nonneg _)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (by linarith [abs_nonneg (v 0)]) (abs_nonneg _)

private theorem inverse_eigen (d : Data) : Eigen d.A⁻¹ d.l⁻¹ d.v := by
  have hp := zero_lt_one.trans d.expanding
  have hm : (d.A⁻¹).val * d.A.val = 1 := d.A.inv_val
  have hrow (i j : Fin 2) :
      ((d.A⁻¹).val i 0 : ℝ) * (d.A.val 0 j : ℝ) +
        ((d.A⁻¹).val i 1 : ℝ) * (d.A.val 1 j : ℝ) =
        ((1 : Matrix (Fin 2) (Fin 2) ℤ) i j : ℝ) := by
    have h := congrArg (fun M => M i j) hm
    simp only [Matrix.mul_apply,Fin.sum_univ_two] at h
    exact_mod_cast h
  intro i
  apply mul_left_cancel₀ hp.ne'
  rw [mul_inv_cancel_left₀ hp.ne']
  calc
    _ = ((1 : Matrix (Fin 2) (Fin 2) ℤ) i 0 : ℝ) * d.v 0 +
        ((1 : Matrix (Fin 2) (Fin 2) ℤ) i 1 : ℝ) * d.v 1 := by
      rw [← hrow i 0,← hrow i 1]
      linarith only [congrArg (fun z => ((d.A⁻¹).val i 0 : ℝ) * z) (d.eigen 0),
        congrArg (fun z => ((d.A⁻¹).val i 1 : ℝ) * z) (d.eigen 1)]
    _ = d.v i := by fin_cases i <;> simp [Matrix.one_apply]

/-- The chosen expanding direction contains no nonzero lattice vector.
The normalization reads the scalar parameter off by pairing with the mode. -/
theorem Data.no_period (d : Data) {s : ℝ}
    (h₀ : ∃ a : ℤ, d.v 0 * s = a) (h₁ : ∃ b : ℤ, d.v 1 * s = b) : s = 0 := by
  have hp := zero_lt_one.trans d.expanding
  have hint (n : ℕ) (i : Fin 2) : ∃ z : ℤ, d.v i * (d.l⁻¹ ^ n * s) = z := by
    induction n generalizing i with
    | zero =>
      rw [pow_zero,one_mul]
      fin_cases i
      · exact h₀
      · exact h₁
    | succ n ih =>
      obtain ⟨a,ha⟩ := ih 0
      obtain ⟨b,hb⟩ := ih 1
      refine ⟨(d.A⁻¹).val i 0 * a + (d.A⁻¹).val i 1 * b,?_⟩
      rw [Int.cast_add,Int.cast_mul,Int.cast_mul,← ha,← hb,
        ← mul_assoc ((d.A⁻¹).val i 0 : ℝ) (d.v 0),← mul_assoc ((d.A⁻¹).val i 1 : ℝ) (d.v 1),
        ← add_mul,inverse_eigen d,pow_succ]
      ring
  have hhalf (n : ℕ) : ∃ z : ℤ, d.l⁻¹ ^ n * s / 2 = z := by
    obtain ⟨a,ha⟩ := hint n 0
    obtain ⟨b,hb⟩ := hint n 1
    refine ⟨d.k 0 * a + d.k 1 * b,?_⟩
    rw [Int.cast_add,Int.cast_mul,Int.cast_mul,← ha,← hb,
      ← mul_assoc (d.k 0 : ℝ) (d.v 0),← mul_assoc (d.k 1 : ℝ) (d.v 1),
      ← add_mul,← frequency,d.normal]
    ring
  have hlim : Tendsto (fun n : ℕ => d.l⁻¹ ^ n * s / 2) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (inv_pos.mpr hp).le
      (inv_lt_one_of_one_lt₀ d.expanding)).mul_const s).div_const 2
  obtain ⟨n,hn⟩ := (hlim.eventually (Ioo_mem_nhds (by norm_num : (-1:ℝ) < 0) one_pos)).exists
  obtain ⟨z,hz⟩ := hhalf n
  have hsmall : |(z : ℝ)| < 1 := by rw [← hz]; exact abs_lt.mpr hn
  rw [← Int.cast_abs,← Int.cast_one,Int.cast_lt,Int.abs_lt_one_iff] at hsmall
  rw [hsmall,Int.cast_zero] at hz
  by_contra hs
  exact (div_ne_zero (mul_ne_zero (pow_ne_zero n (inv_ne_zero hp.ne')) hs) two_ne_zero) hz

theorem Data.fst_ne_zero (d : Data) : d.v 0 ≠ 0 := by
  intro h₀
  have h₁ : d.v 1 ≠ 0 := by
    intro h₁
    have ht := d.normal
    norm_num [frequency,h₀,h₁] at ht
  exact inv_ne_zero h₁ (d.no_period ⟨0,by simp [h₀]⟩ ⟨1,by simp [h₁]⟩)

theorem Data.slope_irrational (d : Data) : Irrational (d.v 1 / d.v 0) := by
  rw [irrational_iff_ne_rational]
  intro a b hb he
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  apply div_ne_zero hb' d.fst_ne_zero
  refine d.no_period ⟨b,mul_div_cancel₀ _ d.fst_ne_zero⟩ ⟨a,?_⟩
  rw [← mul_div_assoc,div_eq_iff d.fst_ne_zero]
  exact (div_eq_div_iff d.fst_ne_zero hb').mp he

private theorem orbit_return (d : Data) (n : ℤ) (x : X) :
    orbit d.v (n / d.v 0) x =
      (x.1,x.2 + n • ((d.v 1 / d.v 0 : ℝ) : UnitAddCircle)) := by
  have hn : ((n : ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff _).mpr ⟨n,by rw [zsmul_eq_mul,mul_one]⟩
  have hs : d.v 1 * (n / d.v 0) = n • (d.v 1 / d.v 0) := by
    rw [zsmul_eq_mul]
    ring
  simp only [orbit,mul_div_cancel₀ _ d.fst_ne_zero,hn,add_zero,hs,AddCircle.coe_zsmul]

theorem dense_orbit (d : Data) (x : X) : DenseRange (fun t => orbit d.v t x) := by
  have hd : DenseRange (fun n : ℤ => n • ((d.v 1 / d.v 0 : ℝ) : UnitAddCircle)) :=
    (AddCircle.denseRange_zsmul_coe_iff (a := d.v 1 / d.v 0) (p := (1:ℝ))).mpr
      (by simpa using d.slope_irrational)
  intro y
  obtain ⟨u,hu⟩ := QuotientAddGroup.mk_surjective (y.1 - x.1)
  change (u : UnitAddCircle) = y.1 - x.1 at hu
  let z := orbit d.v (u / d.v 0) x
  have hz : z.1 = y.1 := by
    change x.1 + ((d.v 0 * (u / d.v 0) : ℝ) : UnitAddCircle) = y.1
    rw [mul_div_cancel₀ _ d.fst_ne_zero,hu,add_sub_cancel]
  let g : UnitAddCircle → X := fun w => (z.1,z.2 + w)
  have hg : Continuous g := continuous_const.prodMk (continuous_const.add continuous_id)
  have heq : g (y.2 - z.2) = y := by simp [g,hz,add_sub_cancel]
  have hmem := mem_closure_image hg.continuousAt (hd (y.2 - z.2))
  rw [heq] at hmem
  refine closure_mono ?_ hmem
  rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
  exact ⟨n / d.v 0 + u / d.v 0,(orbit_add _ _ _ _).symm.trans (orbit_return d n z)⟩

/-- No nonzero integral character vanishes on this expanding line. -/
theorem Data.frequency_ne_zero (d : Data) {k : Mode} (hk : k ≠ 0) : frequency k d.v ≠ 0 := by
  intro hz
  unfold frequency at hz
  by_cases h₁ : k 1 = 0
  · have h₀ : k 0 = 0 := by simpa [h₁,d.fst_ne_zero] using hz
    apply hk
    ext i
    fin_cases i
    · exact h₀
    · exact h₁
  have h₁' : (k 1 : ℝ) ≠ 0 := by exact_mod_cast h₁
  apply d.slope_irrational.ne_rational (-(k 0)) (k 1)
  rw [div_eq_div_iff d.fst_ne_zero h₁',Int.cast_neg]
  linarith only [hz]

/-- Each point on the line has a unique parameter, even after winding
around the torus. -/
theorem injective_orbit (d : Data) (x : X) : Function.Injective (fun t => orbit d.v t x) := by
  intro s t he
  have hint (i : Fin 2) (hi : ((d.v i * s : ℝ) : UnitAddCircle) =
      ((d.v i * t : ℝ) : UnitAddCircle)) : ∃ z : ℤ, d.v i * (s - t) = z := by
    have hz : ((d.v i * (s - t) : ℝ) : UnitAddCircle) = 0 := by
      rw [mul_sub,AddCircle.coe_sub,hi,sub_self]
    obtain ⟨z,hz'⟩ := (AddCircle.coe_eq_zero_iff _).mp hz
    exact ⟨z,by simpa only [zsmul_eq_mul,mul_one] using hz'.symm⟩
  exact sub_eq_zero.mp (d.no_period
    (hint 0 (add_left_cancel (a := x.1) (congrArg Prod.fst he)))
    (hint 1 (add_left_cancel (a := x.2) (congrArg Prod.snd he))))

end
end LedrappierYoung.Fourier
