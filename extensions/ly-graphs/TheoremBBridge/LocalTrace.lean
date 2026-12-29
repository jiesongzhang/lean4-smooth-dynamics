import TheoremB

/-!
# Local traces and the dimension at the conditioning centre

Adapted from `LedrappierYoung/LocalLaw.lean` in
`jiesongzhang/lean4-ledrappier-young` at
`71467ae9fb1c76111f6a037cc51f642bab5eacc7` (Apache-2.0).
Here the joint label realizes the supremum of the two conditioning
σ-algebras directly. We transfer a limit at the centre of each atom,
so no exact dimension theorem on the whole conditional law is needed.
-/

open MeasureTheory Filter Set Metric
open SmoothDynamics.LocalDimension SmoothDynamics.ConditionalTower
open SmoothDynamics.ConditionalPlaques
open scoped Topology

namespace InvariantGraphs.TwoSided

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [StandardBorelSpace X]
    [BorelSpace X] [SecondCountableTopology X] {μ : Measure X} [IsFiniteMeasure μ]
    {L M : Label X} {d : ℝ}

/-- On a neighbourhood where a refinement leaves the atom unchanged,
its conditional law differs by a positive normalizing factor. -/
private theorem refinement {W : Set X} (hW : ∀ᵐ x ∂μ, x ∈ W)
    (href : L.alg ≤ M.alg)
    (hg : ∀ᵐ x ∂μ, ∃ r : ℝ, 0 < r ∧ ∀ y ∈ W, dist x y < r →
      L.l x = L.l y → M.l x = M.l y) :
    ∀ᵐ x ∂μ, ∃ c : ℝ, 0 < c ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (L.law μ x).real (ball x r) = c * (M.law μ x).real (ball x r) := by
  filter_upwards [hg, ae_real_inter_fiber (μ := μ) (a := L.l) M.meas href,
    ae_ae_condExpKernel L.le hW, ae_same_label (μ := μ) L.meas,
    (L.disintegration μ).ae_ball_pos] with x hx hchain hw hsame hpos
  obtain ⟨R, hR, hlocal⟩ := hx
  let C := {y | M.l y = M.l x}
  have hsub : ball x R ≤ᵐ[L.law μ x] C := by
    filter_upwards [hw, hsame] with y hy he
    exact fun h => (hlocal y hy (by rwa [dist_comm, ← mem_ball]) he.symm).symm
  let := (L.disintegration μ).finite x
  refine ⟨(L.law μ x).real C, (hpos R hR).trans_le ?_, ?_⟩
  · exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
  filter_upwards [Ioo_mem_nhdsGT hR] with r hr
  refine Eq.trans (measureReal_congr (t := ball x r ∩ C) ?_) (hchain _ measurableSet_ball)
  filter_upwards [hsub] with y hy
  exact ⟨fun h => ⟨h, hy (ball_subset_ball hr.2.le h)⟩, fun h => h.1⟩

/-- For locally equal traces on a conull set, the ratio of the two
conditional ball masses is constant at all sufficiently small radii,
in the sense of a multiplicative identity. -/
theorem proportional {W : Set X} (hW : ∀ᵐ x ∂μ, x ∈ W)
    (hg : ∀ᵐ x ∂μ, ∃ r : ℝ, 0 < r ∧ ∀ y ∈ W, dist x y < r →
      (L.l x = L.l y ↔ M.l x = M.l y)) :
    ∀ᵐ x ∂μ, ∃ c : ℝ, 0 < c ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (M.law μ x).real (ball x r) = c * (L.law μ x).real (ball x r) := by
  let J : Label X := ⟨L.Y × M.Y, inferInstance, inferInstance,
    fun x => (L.l x, M.l x), L.meas.prodMk M.meas⟩
  have hj : J.alg = L.alg ⊔ M.alg := MeasurableSpace.comap_prodMk L.l M.l
  have ha := refinement (L := L) (M := J) hW (hj.symm ▸ le_sup_left) (by
    filter_upwards [hg] with x hx
    obtain ⟨r, hr, h⟩ := hx
    exact ⟨r, hr, fun y hy hxy he => Prod.ext he ((h y hy hxy).mp he)⟩)
  have hb := refinement (L := M) (M := J) hW (hj.symm ▸ le_sup_right) (by
    filter_upwards [hg] with x hx
    obtain ⟨r, hr, h⟩ := hx
    exact ⟨r, hr, fun y hy hxy he => Prod.ext ((h y hy hxy).mpr he) he⟩)
  filter_upwards [ha, hb] with x hx hy
  obtain ⟨a, ha', hf⟩ := hx
  obtain ⟨b, hb', hg'⟩ := hy
  refine ⟨b / a, div_pos hb' ha', ?_⟩
  filter_upwards [hf, hg'] with r hr hr'
  rw [hr', hr, ← mul_assoc, div_mul_cancel₀ _ ha'.ne']

/-- The local dimension at the conditioning centre is independent of
the label whenever the two atoms have the same germ modulo a null set. -/
theorem transfer {W : Set X} (hW : ∀ᵐ x ∂μ, x ∈ W)
    (hg : ∀ᵐ x ∂μ, ∃ r : ℝ, 0 < r ∧ ∀ y ∈ W, dist x y < r →
      (L.l x = L.l y ↔ M.l x = M.l y))
    (hd : ∀ᵐ x ∂μ, HasLocalDimension (L.law μ x) x d) :
    ∀ᵐ x ∂μ, HasLocalDimension (M.law μ x) x d := by
  filter_upwards [hd, proportional hW hg] with x hx hy
  obtain ⟨c, hc, h⟩ := hy
  apply hx.of_comparison hc hc zero_lt_one zero_lt_one
  filter_upwards [h] with r hr
  rw [one_mul, hr]
  exact ⟨le_rfl, le_rfl⟩

end InvariantGraphs.TwoSided
