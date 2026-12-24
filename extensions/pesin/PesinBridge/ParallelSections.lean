import RenormalisationCLT.Pesin.Maldonado.Proofs.UnstableHolonomyPatchJacobian

/-!
# Pulling parallel affine sections through arbitrary finite chart segments

Use the inverse graph transform of Castro for all slices at once.
Every pullback is a global graph. Only the induced affine section at
time zero is required to have a small slope.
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

/-- A family of affine sections and all of their backward graphs. -/
structure ParallelSections (C : LyapunovCharts T μ lam δ du ds)
    (A : Coord du ds →L[ℝ] Coord du ds) (v : Coord du ds) where
  near : ‖A - ContinuousLinearMap.id ℝ (Coord du ds)‖ ≤ 1 / 4
  F : CSGraphFoliation du ds
  level : ∀ y, F.leaf y = {p | (A p + v).1 = (A y + v).1}
  lip : ∀ y, LipschitzWith 1 (F.Φ y)
  parallel : ∀ y b c, fderiv ℝ (F.Φ y) b = fderiv ℝ (F.Φ y) c
  graphs : ∀ x ∈ C.reg, ∀ k y, ∃ g : Eu ds → Eu du,
    ContDiff ℝ 1 g ∧ (∀ b, ‖fderiv ℝ g b‖ ≤ 1) ∧ C.fakeLeaf x k F y = {p | p.1 = g p.2}

private theorem unit_lip {g : Eu ds → Eu du} (hg : ContDiff ℝ 1 g)
    (hD : ∀ b, ‖fderiv ℝ g b‖ ≤ 1) : LipschitzWith 1 g := by
  apply lipschitzWith_of_nnNorm_fderiv_le (hg.differentiable one_ne_zero)
  exact fun z => NNReal.coe_le_coe.mp (hD z)

theorem exists_parallel_sections (hl : 0 < lam) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀,
      2 * δ / (1 - Real.exp (-lam + Real.sqrt δ)) + 1 / 2 ≤ 1 →
      ∀ (T : M ≃ₜ M) (μ : Measure M) (du ds : ℕ) (C : LyapunovCharts T μ lam δ du ds)
        (A : Coord du ds →L[ℝ] Coord du ds) (v : Coord du ds),
        ‖A - ContinuousLinearMap.id ℝ (Coord du ds)‖ ≤ 1 / 4 →
          Nonempty (ParallelSections C A v) := by
  obtain ⟨_, d, _, hd, hgraph⟩ := fakeLeaf_graph_proof (M := M) lam hl
  refine ⟨min d (lam ^ 2), lt_min hd (sq_pos_of_pos hl), ?_⟩
  intro δ hδ hb T μ du ds C A v hA
  have hsmall : -lam + Real.sqrt δ < 0 := by
    linarith [(Real.sqrt_lt' hl).2 (hδ.2.trans_le (min_le_right _ _))]
  obtain ⟨F, hf, hs, hp⟩ := exists_csGraphFoliation_of_affine_transition A v
    (e := 1/4) (by simpa using hA) (by norm_num)
  have hs' (y : Coord du ds) (b : Eu ds) : ‖fderiv ℝ (F.Φ y) b‖ ≤ 1 / 2 := by
    exact (hs y b).trans (by norm_num)
  refine ⟨⟨hA, F, hf, fun y => unit_lip (F.contDiff y) (fun b =>
    (hs' y b).trans (by norm_num)), hp, ?_⟩⟩
  intro x hx n y
  obtain ⟨g, hg, heq, hD⟩ := hgraph δ ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩ T μ du ds C
    x hx n F (1/2) (by norm_num) hs' y
  refine ⟨g, hg, fun b => (hD b).trans ?_, heq⟩
  have hle : Real.exp ((-lam + Real.sqrt δ) * n) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hsmall.le (Nat.cast_nonneg _))
  exact (add_le_add le_rfl (mul_le_of_le_one_left (by norm_num) hle)).trans hb

namespace ParallelSections

variable (P : ParallelSections C A v)

theorem graph_lip (x : M) (hx : x ∈ C.reg) (n : ℕ) (y : Coord du ds) :
    ∃ g : Eu ds → Eu du, LipschitzWith 1 g ∧ C.fakeLeaf x n P.F y = {p | p.1 = g p.2} := by
  obtain ⟨g, h, hd, hg⟩ := P.graphs x hx n y
  exact ⟨g, unit_lip h hd, hg⟩

/-- All depths of the same terminal section, based at a fixed chart. -/
structure Sheet (P : ParallelSections C A v) (w : M) (p : Coord du ds) where
  g : ℕ → Eu ds → Eu du
  smooth : ∀ i, ContDiff ℝ 1 (g i)
  slope : ∀ i b, ‖fderiv ℝ (g i) b‖ ≤ 1
  eq : ∀ i (z : Coord du ds), z.1 = g i z.2 ↔
    C.fwd ((⇑T.symm)^[i] w) i z ∈ P.F.leaf p

theorem sheet (hw : w ∈ C.reg) (p : Coord du ds) : Nonempty (P.Sheet w p) := by
  choose g hg hd he using fun i : ℕ =>
    P.graphs _ (C.symm_iterate_mem_reg hw i) i (C.bwd w i p)
  refine ⟨⟨g, hg, hd, ?_⟩⟩
  intro i z
  have h : z ∈ C.fakeLeaf ((⇑T.symm)^[i] w) i P.F (C.bwd w i p) ↔
      C.fwd ((⇑T.symm)^[i] w) i z ∈ P.F.leaf p := by
    unfold LyapunovCharts.fakeLeaf
    rw [mem_preimage, C.fwd_bwd]
  rwa [he] at h

variable {P} (G : P.Sheet w p)

theorem Sheet.lip (n : ℕ) : LipschitzWith 1 (G.g n) :=
  unit_lip (G.smooth n) (G.slope n)

theorem Sheet.anchor (n : ℕ) (y : Coord du ds) (hy : (A y + v).1 = (A p + v).1) :
    (C.bwd w n y).1 = G.g n (C.bwd w n y).2 := by
  rw [G.eq, C.fwd_bwd, P.level]
  exact hy

end ParallelSections

end SmoothDynamics.Pesin
