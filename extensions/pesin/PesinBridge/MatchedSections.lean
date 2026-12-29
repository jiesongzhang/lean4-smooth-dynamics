import PesinBridge.SheetParameter

/-!
# Matching two sections at equal slow coordinate

For a pair with backward decay, take the slow coordinate of the
second point at depth n. The corresponding point on the first
pullback is close to the first point throughout the segment. The two
terminal parameter maps have the same affine correction in their
Jacobian ratio.
-/

open Set Metric MeasureTheory Filter Topology
open scoped NNReal ContDiff
open RenormalisationCLT.Pesin.Maldonado

noncomputable section

namespace SmoothDynamics.Pesin

variable {M : Type*} [MetricSpace M] [MeasurableSpace M]
    {T : M ≃ₜ M} {μ : Measure M} {lam δ : ℝ} {du ds : ℕ}
    {C : LyapunovCharts T μ lam δ du ds} {w : M}
    {A : Coord du ds →L[ℝ] Coord du ds} {v p q : Coord du ds}

open ChartBA10

namespace ParallelSections

variable {P : ParallelSections C A v} {G : P.Sheet w p} {H : P.Sheet w q}
    {n : ℕ} (E : Parameter G n) (B : Parameter H n)

theorem label (P : ParallelSections C A v) (p : Coord du ds) (b : Eu ds) :
    (A (P.F.Φ p b, b) + v).1 = (A p + v).1 := by
  have h : (P.F.Φ p b, b) ∈ P.F.leaf p := rfl
  rwa [P.level] at h

theorem Sheet.slope_eq (G : P.Sheet w p) (H : P.Sheet w q) (b c : Eu ds) :
    fderiv ℝ (G.g 0) b = fderiv ℝ (H.g 0) c := by
  have h (p : Coord du ds) (G : P.Sheet w p) : G.g 0 = P.F.Φ p :=
    funext fun z => (G.eq 0 (G.g 0 z, z)).mp rfl
  rw [h p G, h q H]
  exact (fderiv_eq_of_parallel_affine_sections A v P.near (by norm_num)
    (P.F.contDiff p) (P.F.contDiff q) (P.label p) (P.label q) b).trans (P.parallel q b c)

/-- The determinant of the comparison map is a quotient of the
projected Jacobians in the orbit chart. -/
theorem Parameter.det_eq (b : Eu ds) :
    |cdet (fderiv ℝ (E.e.symm.trans B.e) (E.e b))| =
      |cdet (fderiv ℝ (backwardGraphProjection C w H.g n) b)| /
        |cdet (fderiv ℝ (backwardGraphProjection C w G.g n) b)| := by
  exact abs_cdet_modelHolonomy_eq_of_parallel_sections A v P.near (by norm_num)
    (P.F.contDiff p) (P.F.contDiff q) (P.label p) (P.label q) (P.parallel q)
    (G.base n) (H.base n) E.e B.e (G.base_smooth n) (H.base_smooth n) E.smooth E.inverse
    B.smooth E.read_base B.read_base b

/-- Error along the entire segment after changing the starting slow coordinate. -/
theorem Sheet.error (G : P.Sheet w p) (hw : w ∈ C.reg) (hδ : 0 ≤ δ)
    {γ L : ℝ} (hγ : 2 * δ ≤ γ) (hL : 0 ≤ L)
    (n : ℕ) {y : Coord du ds} (hy : (A y + v).1 = (A p + v).1)
    {b : Eu ds} (hb : ‖b - (C.bwd w n y).2‖ ≤ L * Real.exp (-γ * n)) :
    ∀ i ≤ n, ‖C.bwd w i (G.point n b) - C.bwd w i y‖ ≤ L * Real.exp (-γ * i) := by
  let x := (⇑T.symm)^[n] w
  have hw' : (⇑T)^[n] x = w :=
    (show Function.LeftInverse (⇑T) (⇑T.symm) from T.apply_symm_apply).iterate n _
  have hclose : ‖((G.g n b, b) : Coord du ds) - C.bwd w n y‖ ≤ L * Real.exp (-γ * n) := by
    have h := G.graph_norm n b (C.bwd w n y).2
    rw [← G.anchor n y hy, Prod.mk.eta] at h
    exact h.trans_le hb
  have hmem : (G.g n b, b) ∈ C.fakeLeaf x n P.F (C.bwd w n y) := by
    change G.point n b ∈ P.F.leaf (C.fwd ((⇑T.symm)^[n] w) n (C.bwd w n y))
    rw [C.fwd_bwd, P.level]
    have h := G.mem n b
    rw [P.level] at h
    exact Eq.trans h hy.symm
  have h := norm_bwd_sub_le_of_transverse_patch C (C.symm_iterate_mem_reg hw n) hδ
    P.F n (G.g n b, b) (C.bwd w n y) hmem (fun z hz k _ u => P.graph_lip z hz k u)
    hγ hL hclose
  rw [hw', C.fwd_bwd] at h
  exact h

/-- Match at depth n. The estimate holds simultaneously for all exact pairs
landing on the same two sections. -/
theorem Parameter.matching (hw : w ∈ C.reg) (hδ : 0 ≤ δ)
    {γ D : ℝ} (hγ : 2 * δ ≤ γ) (hD : 0 ≤ D)
    {y z : Coord du ds} (hy : (A y + v).1 = (A p + v).1)
    (hz : (A z + v).1 = (A q + v).1)
    (hd : ∀ i ≤ n, ‖C.bwd w i y - C.bwd w i z‖ ≤ D * Real.exp (-γ * i)) :
    ∃ b : Eu ds, B.e b = (A z + v).2 ∧
      dist (E.e b) (A y + v).2 ≤ 2 * (Real.exp δ + δ)^n * (D * Real.exp (-γ * n)) ∧
      (∀ i ≤ n, ‖C.bwd w i (G.point n b) - C.bwd w i y‖ ≤ D * Real.exp (-γ * i)) ∧
      ∀ i ≤ n, ‖C.bwd w i (G.point n b) - C.bwd w i (H.point n b)‖ ≤
        (D + D) * Real.exp (-γ * i) := by
  let b := (C.bwd w n z).2
  have hb : ‖b - (C.bwd w n y).2‖ ≤ D * Real.exp (-γ * n) := by
    rw [norm_sub_rev]
    exact (norm_snd_le (C.bwd w n y - C.bwd w n z)).trans (hd n le_rfl)
  refine ⟨b, B.anchor hz, ?_, G.error hw hδ hγ hD n hy hb, ?_⟩
  · rw [← E.anchor hy]
    exact (E.growth hw hδ b _).trans (mul_le_mul_of_nonneg_left hb (by positivity))
  intro i hi
  have hpoint : H.point n b = z := H.point_anchor n hz
  rw [hpoint, add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (C.bwd w i y) _).trans
    (add_le_add (G.error hw hδ hγ hD n hy hb i hi) (hd i hi))

end ParallelSections

end SmoothDynamics.Pesin
