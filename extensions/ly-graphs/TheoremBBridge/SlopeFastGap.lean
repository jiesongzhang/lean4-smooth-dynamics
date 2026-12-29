import TheoremBBridge.SlopeMotion

/-!
# A contraction estimate for the fast direction

In coordinates at the fast line we need only the two transverse
components of a unit representative. There is no projective
denominator in this estimate. Uniform domination at nearby points
contracts both components, including the center component.
-/

open Filter Set InvariantGraphs.CenterProjective InvariantGraphs.ExampleVertical
open InvariantGraphs.ExampleProjective InvariantGraphs.SlopeSum

namespace LedrappierYoung.StrongArc

noncomputable section

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {X : Type} [MetricSpace X] {E : X → H ≃L[ℝ] W}
    {f : X ≃ X} {A : X → W ≃L[ℝ] W} {d : X → Fin 3 → ℝ}

structure FastGap (d : X → Fin 3 → ℝ) where
  θ : ℝ
  ρ : ℝ
  S : ℝ
  hθ : 0 ≤ θ
  hθlt : θ < 1
  hρ : 0 < ρ
  hS : 1 ≤ S
  upper : ∀ x, |d x 2| ≤ S
  gap : ∀ x y, dist x y ≤ ρ → |d x 1| ≤ θ * |d y 2|

theorem exists_fastGap [CompactSpace X] [Nonempty X]
    (hc : Continuous (fun x => |d x 1|)) (hu : Continuous (fun x => |d x 2|))
    (hp : ∀ x, 1 ≤ |d x 2|) (hg : ∀ x, |d x 1| < |d x 2|) : Nonempty (FastGap d) := by
  have hpos (x) := zero_lt_one.trans_le (hp x)
  have hr : Continuous (fun p : X × X => |d p.1 1| / |d p.2 2|) :=
    (hc.comp continuous_fst).div (hu.comp continuous_snd) fun p => (hpos p.2).ne'
  have hd := hc.div hu (fun x => (hpos x).ne')
  obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hd.continuousOn
  obtain ⟨y, _, hy⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hu.continuousOn
  let a := |d x 1| / |d x 2|
  have ha : 0 ≤ a := div_nonneg (abs_nonneg _) (abs_nonneg _)
  obtain ⟨θ, hθ, hθ'⟩ := exists_between ((div_lt_one (hpos x)).mpr (hg x))
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hr)
    (θ - a) (sub_pos.mpr hθ)
  refine ⟨θ, δ/2, |d y 2|, ha.trans hθ.le, hθ', half_pos hδ, hp _,
    fun z => hy (mem_univ z), fun z w hzw => ?_⟩
  have hh : dist (z,w) (z,z) < δ := by
    simpa only [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_comm w z]
      using hzw.trans_lt (half_lt_self hδ)
  have hh' := h hh
  rw [Real.dist_eq] at hh'
  have hz : |d z 1| / |d z 2| ≤ a := hx (mem_univ z)
  exact (div_le_iff₀ (hpos w)).mp (by linarith only [hz, (abs_lt.mp hh').2])

def fastCoords (E : X → H ≃L[ℝ] W) (x y : X) : H := (E x).symm (E y (axis 2))

def transverse (E : X → H ≃L[ℝ] W) (x y : X) : ℝ :=
  max |(fastCoords E x y).1.1| |(fastCoords E x y).2|

omit [MetricSpace X] in
theorem transverse_nonneg (E : X → H ≃L[ℝ] W) (x y : X) : 0 ≤ transverse E x y :=
  (abs_nonneg _).trans (le_max_left _ _)

namespace Motion

variable (P : Motion f A E d)

include P in
theorem slow_le_center (x : X) : |d x 0| ≤ |d x 1| := by
  have h := (P.slow x).trans P.hθlt.le
  rw [abs_div] at h
  exact (div_le_one (P.hm.trans_le (P.center x))).mp h

theorem transverse_bound (x y : X) : transverse E x y ≤ P.K := by
  have h : ‖fastCoords E x y‖ ≤ P.K := by
    simpa only [fastCoords, P.unit, mul_one] using P.inv x (E y (axis 2))
  obtain ⟨ha, _, hc⟩ := Axes.components (fastCoords E x y)
  exact (max_le ha hc).trans h

theorem fast_homogeneous (x y : X) :
    let p := fastCoords E x y
    ∃ r : H, ‖r‖ ≤ P.K * P.L * dist x y ∧
      d y 2 • fastCoords E (f x) (f y) =
        ((d x 0 * p.1.1, d x 2 * p.1.2), d x 1 * p.2) + r := by
  let w := E y (axis 2)
  let r := (E (f x)).symm (A y w - A x w)
  refine ⟨r, ?_, ?_⟩
  · rw [mul_assoc]
    exact (P.inv _ _).trans (mul_le_mul_of_nonneg_left (P.lip x y w (P.unit y 2)) P.positive.le)
  · dsimp only [r, w]
    apply (E (f x)).injective
    rw [map_smul, map_add, ContinuousLinearEquiv.apply_symm_apply, ← P.diagonal]
    simp only [fastCoords, ContinuousLinearEquiv.apply_symm_apply, P.step]
    abel

theorem transverse_step (G : FastGap d) (x y : X) (hxy : dist x y ≤ G.ρ) :
    transverse E (f x) (f y) ≤ G.θ * transverse E x y + P.K * P.L * dist x y := by
  obtain ⟨r, hr, he⟩ := P.fast_homogeneous x y
  obtain ⟨h₀, _, h₁⟩ := Axes.components r
  have hc := G.gap x y hxy
  have hb {j a a' e : ℝ} (hj : |j| ≤ |d x 1|) (ha : |a| ≤ transverse E x y)
      (he' : |e| ≤ ‖r‖) (h : d y 2 * a' = j*a + e) :
      |a'| ≤ G.θ * transverse E x y + P.K * P.L * dist x y := by
    refine le_of_mul_le_mul_left ?_ (one_pos.trans_le (P.fast y))
    rw [← abs_mul, h, mul_add, mul_left_comm |d y 2| G.θ, ← mul_assoc]
    refine (abs_add_le _ _).trans (add_le_add ?_ ((he'.trans hr).trans
      (le_mul_of_one_le_left ((norm_nonneg _).trans hr) (P.fast _))))
    rw [abs_mul]
    exact mul_le_mul (hj.trans hc) ha (abs_nonneg _) (mul_nonneg G.hθ (abs_nonneg _))
  exact max_le (hb (P.slow_le_center x) (le_max_left _ _) h₀
    (congrArg (fun z : H => z.1.1) he)) (hb le_rfl (le_max_right _ _) h₁ (congrArg Prod.snd he))

/-- Strong directions are Lipschitz along pairs with uniformly close
pasts. The proof uses boundedness at every past time. -/
theorem transverse_past (G : FastGap d) {x y : X} {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ G.ρ)
    (hp : ∀ n : ℕ, dist (f.symm^[n] x) (f.symm^[n] y) ≤ r) :
    transverse E x y ≤ P.K * P.L / (1-G.θ) * r := by
  let a := fun n : ℕ => transverse E (f.symm^[n] x) (f.symm^[n] y)
  have he (i) : |a i| = a i := abs_of_nonneg (transverse_nonneg _ _ _)
  have hK := mul_nonneg P.positive.le P.hL
  suffices h : |a 0| ≤ P.K * P.L / (1-G.θ) * r by rw [he] at h; exact h
  refine stable_past G.hθ G.hθlt hK hr
    (fun i => (he i).trans_le (P.transverse_bound _ _)) (fun i => ?_)
  rw [he, he]
  have hh := P.transverse_step G _ _ ((hp (i+1)).trans hr')
  have h := hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hp (i+1)) hK))
  simpa only [a, Function.iterate_succ_apply', Equiv.apply_symm_apply] using h

end Motion

end

end LedrappierYoung.StrongArc
