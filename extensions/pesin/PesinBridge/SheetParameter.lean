import PesinBridge.ParallelSections

/-!
# Smooth parameters on the entire pulled-back transversal

The common parameter is the slow coordinate at depth n. Its image
in the reference affine coordinates is a global diffeomorphism. This
uses the base transport and affine change lemmas in Castro's
UnstableHolonomyLocal and UnstableHolonomyAffineBases.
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
namespace ParallelSections

variable {P : ParallelSections C A v} (G : P.Sheet w p)

/-- Unprojected endpoint of the pulled-back graph. -/
def Sheet.point (n : ℕ) (b : Eu ds) :=
  C.fwd ((⇑T.symm)^[n] w) n (G.g n b, b)

theorem Sheet.mem (n : ℕ) (b : Eu ds) : G.point n b ∈ P.F.leaf p :=
  (G.eq n _).mp rfl

theorem Sheet.back (n : ℕ) (b : Eu ds) :
    C.bwd w n (G.point n b) = (G.g n b, b) := by
  have h : (⇑T)^[n] ((⇑T.symm)^[n] w) = w :=
    (show Function.LeftInverse (⇑T) (⇑T.symm) from T.apply_symm_apply).iterate n _
  exact (congrArg (fun z => C.bwd z n (G.point n b)) h.symm).trans (C.bwd_fwd _ _ _)

theorem Sheet.point_anchor (n : ℕ) {y : Coord du ds} (hy : (A y + v).1 = (A p + v).1) :
    G.point n (C.bwd w n y).2 = y := by
  unfold point
  rw [← G.anchor n y hy, Prod.mk.eta, C.fwd_bwd]

/-- Slow-coordinate base map, before reading the affine coordinates. -/
def Sheet.base (n : ℕ) : Eu ds ≃ₜ Eu ds :=
  fwdTransversalBase C ((⇑T.symm)^[n] w) n (G.smooth n).continuous
    (P.F.contDiff p).continuous (G.eq n)

theorem Sheet.base_smooth (n : ℕ) : ContDiff ℝ 1 (G.base n) :=
  ((contDiff_fwd_of_charts C _ n).comp ((G.smooth n).prodMk contDiff_id)).snd

theorem Sheet.base_inv (n : ℕ) : ContDiff ℝ 1 (G.base n).symm :=
  ((contDiff_bwd C ((⇑T)^[n] ((⇑T.symm)^[n] w)) n).comp
    ((P.F.contDiff p).prodMk contDiff_id)).snd

theorem Sheet.base_apply (n : ℕ) (b : Eu ds) :
    G.point n b = (P.F.Φ p (G.base n b), G.base n b) :=
  Prod.ext (G.mem n b) rfl

theorem Sheet.base_eq (n : ℕ) :
    (G.base n : Eu ds → Eu ds) = backwardGraphProjection C w G.g n := rfl

/-- Parameter map into the given affine coordinates. -/
structure Parameter (G : P.Sheet w p) (n : ℕ) where
  e : Eu ds ≃ₜ Eu ds
  smooth : ContDiff ℝ 1 e
  inverse : ContDiff ℝ 1 e.symm
  read : ∀ b, e b = (A (G.point n b) + v).2
  bound : ∀ b c, dist (e b) (e c) ≤ 2 * dist (G.base n b) (G.base n c)

theorem Sheet.parameter (n : ℕ) : Nonempty (Parameter G n) := by
  obtain ⟨S, hS, hs, hi, hl⟩ := exists_smooth_stableBase_of_affine_transition A v
    (e := 1/4) (by simpa using P.near) (by norm_num) (P.F.contDiff p) (P.lip p)
  refine ⟨⟨(G.base n).trans S, hs.comp (G.base_smooth n),
    (G.base_inv n).comp hi, ?_, ?_⟩⟩
  · intro b
    rw [G.base_apply]
    exact hS _
  · intro b c
    simpa using hl.dist_le_mul (G.base n b) (G.base n c)

variable {G} {n : ℕ} (E : Parameter G n)

theorem Parameter.anchor {y : Coord du ds} (hy : (A y + v).1 = (A p + v).1) :
    E.e (C.bwd w n y).2 = (A y + v).2 := by
  rw [E.read, G.point_anchor n hy]

theorem Parameter.read_base (b : Eu ds) :
    E.e b = (A (P.F.Φ p (G.base n b), G.base n b) + v).2 := by
  rw [E.read, G.base_apply]

theorem Sheet.graph_norm (G : P.Sheet w p) (n : ℕ) (b c : Eu ds) :
    ‖((G.g n b, b) : Coord du ds) - (G.g n c, c)‖ = ‖b - c‖ := by
  have h := (G.lip n).dist_le_mul b c
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm] at h
  exact max_eq_right h

theorem Parameter.growth (hw : w ∈ C.reg) (hδ : 0 ≤ δ) (b c : Eu ds) :
    dist (E.e b) (E.e c) ≤ 2 * (Real.exp δ + δ) ^ n * ‖b - c‖ := by
  have hmem : (G.g n b, b) ∈ C.fakeLeaf ((⇑T.symm)^[n] w) n P.F (G.g n c, c) := by
    change (G.point n b).1 = P.F.Φ (G.point n c) (G.point n b).2
    rw [P.F.eq_of_mem p (G.point n c) (G.mem n c)]
    exact G.mem n b
  have hh := norm_fwd_sub_le_of_pullback_transversal C (C.symm_iterate_mem_reg hw n) hδ
    P.F n (G.g n c, c) (G.g n b, b) hmem (fun x hx k _ y => P.graph_lip x hx k y) n le_rfl
  rw [G.graph_norm, norm_sub_rev c b] at hh
  refine (E.bound b c).trans ?_
  rw [mul_assoc, dist_comm, dist_eq_norm]
  exact mul_le_mul_of_nonneg_left ((norm_snd_le (G.point n c - G.point n b)).trans hh) (by norm_num)

end ParallelSections

end SmoothDynamics.Pesin
