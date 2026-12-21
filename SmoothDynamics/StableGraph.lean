/-
Copyright (c) 2026 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Uniform
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Stable graphs in a hyperbolic product

For a map on a product of metric spaces, ask for uniform contraction in the first
coordinate forwards and in the second coordinate backwards. A single contraction
on bounded sequences gives a bounded forward trajectory for every initial first
coordinate. Comparing bounded trajectories proves the graph and tracking estimates.

* `IsCrossContracting.dist_iterate_le_of_bddAbove` works even for unbounded orbits
  if their mutual separation stays bounded.
* `IsCrossContracting.exists_stableGraph` gives the stable set of the unique fixed
  point as a Lipschitz graph over the entire first factor, assuming completeness.
* `isCrossContracting_perturbation` verifies the hypotheses for small Lipschitz
  perturbations of a product of contracting and expanding maps.

The assumptions here are global. Localizing to coordinate charts and proving
differentiability of the graph are separate questions.
-/

@[expose] public section

open scoped NNReal Topology
open BoundedContinuousFunction Filter

namespace SmoothDynamics.StableGraph

noncomputable section

variable {S U : Type*} [MetricSpace S] [MetricSpace U]
variable {F : S × U → S × U} {q : ℝ≥0}

/-- The first output depends contractively on the input. Given the first input and
the second output, the second input exists and depends contractively on these data. -/
structure IsCrossContracting (F : S × U → S × U) (q : ℝ≥0) : Prop where
  lt_one : q < 1
  horizontal (z w : S × U) : dist (F z).1 (F w).1 ≤ q * dist z w
  vertical (z w : S × U) :
    dist z.2 w.2 ≤ q * max (dist z.1 w.1) (dist (F z).2 (F w).2)
  onto (s : S) (u : U) : ∃ v, (F (s, v)).2 = u

/-- The set of points whose forward orbits have bounded range. -/
def boundedSet (F : S × U → S × U) : Set (S × U) :=
  {z | Bornology.IsBounded (Set.range fun n : ℕ ↦ F^[n] z)}

theorem mapsTo_boundedSet (F : S × U → S × U) :
    Set.MapsTo F (boundedSet F) (boundedSet F) := by
  intro z hz
  change Bornology.IsBounded (Set.range fun n : ℕ ↦ F^[n] z) at hz
  change Bornology.IsBounded (Set.range fun n : ℕ ↦ F^[n] (F z))
  apply Bornology.IsBounded.subset hz
  rintro _ ⟨n, rfl⟩
  exact ⟨n + 1, Function.iterate_succ_apply F n z⟩

private def orbit {z : S × U} (hz : z ∈ boundedSet F) : ℕ →ᵇ S × U :=
  ⟨⟨fun n ↦ F^[n] z, continuous_of_discreteTopology⟩, Metric.isBounded_range_iff.mp hz⟩

/-- Two bounded forward orbits have bounded mutual separation. -/
theorem bddAbove_dist {z w : S × U} (hz : z ∈ boundedSet F) (hw : w ∈ boundedSet F) :
    BddAbove (Set.range fun n : ℕ ↦ dist (F^[n] z) (F^[n] w)) := by
  refine ⟨dist (orbit hz) (orbit hw), ?_⟩
  rintro _ ⟨n, rfl⟩
  exact dist_coe_le_dist (f := orbit hz) (g := orbit hw) n

namespace IsCrossContracting

variable (hf : IsCrossContracting F q) {z w : S × U}

include hf

private theorem orbit_dist_le
    (hbdd : BddAbove (Set.range fun n : ℕ ↦ dist (F^[n] z) (F^[n] w))) :
    (⨆ n : ℕ, dist (F^[n] z) (F^[n] w)) ≤ dist z.1 w.1 := by
  let D := ⨆ n : ℕ, dist (F^[n] z) (F^[n] w)
  have hb (n : ℕ) : dist (F^[n] z) (F^[n] w) ≤ D := le_ciSup hbdd n
  by_contra! h
  have hq : q * D < D := mul_lt_of_lt_one_left (lt_of_le_of_lt dist_nonneg h)
    (NNReal.coe_lt_one.mpr hf.lt_one)
  suffices D ≤ max (dist z.1 w.1) (q * D) from (max_lt h hq).not_ge this
  refine ciSup_le fun n ↦ ?_
  rw [Prod.dist_eq]
  apply max_le
  · cases n with
    | zero => exact le_max_left _ _
    | succ n =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (hf.horizontal _ _).trans
        ((mul_le_mul_of_nonneg_left (hb n) q.coe_nonneg).trans (le_max_right _ _))
  · have hs := hb (n + 1)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at hs
    exact (hf.vertical _ _).trans
      ((mul_le_mul_of_nonneg_left (max_le (max_le_iff.mp (hb n)).1
        (max_le_iff.mp hs).2) q.coe_nonneg).trans (le_max_right _ _))

/-- Uniformly close orbits have initial separation in the stable cone. -/
theorem dist_snd_le_of_bddAbove
    (h : BddAbove (Set.range fun n : ℕ ↦ dist (F^[n] z) (F^[n] w))) :
    dist z.2 w.2 ≤ q * dist z.1 w.1 := by
  have hs : dist (F z) (F w) ≤ dist z.1 w.1 := (le_ciSup h 1).trans (hf.orbit_dist_le h)
  exact (hf.vertical _ _).trans
    (mul_le_mul_of_nonneg_left (max_le le_rfl (max_le_iff.mp hs).2) q.coe_nonneg)

/-- For a pair with bounded forward separation, the first coordinate realizes the distance. -/
theorem dist_eq_of_bddAbove
    (h : BddAbove (Set.range fun n : ℕ ↦ dist (F^[n] z) (F^[n] w))) :
    dist z w = dist z.1 w.1 :=
  max_eq_left ((hf.dist_snd_le_of_bddAbove h).trans
    (mul_le_of_le_one_left dist_nonneg (NNReal.coe_lt_one.mpr hf.lt_one).le))

/-- Bounded forward separation forces exponential tracking, even for unbounded trajectories. -/
theorem dist_iterate_le_of_bddAbove
    (h : BddAbove (Set.range fun n : ℕ ↦ dist (F^[n] z) (F^[n] w))) (n : ℕ) :
    dist (F^[n] z) (F^[n] w) ≤ (q : ℝ) ^ n * dist z.1 w.1 := by
  have htail (m : ℕ) :
      BddAbove (Set.range fun k : ℕ ↦ dist (F^[k] (F^[m] z)) (F^[k] (F^[m] w))) := by
    refine h.mono ?_
    rintro _ ⟨k, rfl⟩
    exact ⟨k + m, by simp only [Function.iterate_add_apply]⟩
  induction n with
  | zero =>
    rw [pow_zero, one_mul]
    exact (hf.dist_eq_of_bddAbove h).le
  | succ n ih =>
    rw [hf.dist_eq_of_bddAbove (htail (n + 1)), Function.iterate_succ_apply',
      Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact (hf.horizontal _ _).trans (mul_le_mul_of_nonneg_left ih q.coe_nonneg)

/-- The graph over the projection of the bounded set has Lipschitz constant at most `q`. -/
theorem dist_snd_le (hz : z ∈ boundedSet F) (hw : w ∈ boundedSet F) :
    dist z.2 w.2 ≤ q * dist z.1 w.1 :=
  hf.dist_snd_le_of_bddAbove (bddAbove_dist hz hw)

/-- Projection to the first coordinate preserves all distances on the bounded set. -/
theorem dist_eq (hz : z ∈ boundedSet F) (hw : w ∈ boundedSet F) :
    dist z w = dist z.1 w.1 :=
  hf.dist_eq_of_bddAbove (bddAbove_dist hz hw)

/-- Every two bounded forward orbits track one another exponentially. -/
theorem dist_iterate_le (hz : z ∈ boundedSet F) (hw : w ∈ boundedSet F) (n : ℕ) :
    dist (F^[n] z) (F^[n] w) ≤ (q : ℝ) ^ n * dist z.1 w.1 :=
  hf.dist_iterate_le_of_bddAbove (bddAbove_dist hz hw) n

/-- If `w` is fixed, the stable set of `w` consists exactly of forward-bounded points. -/
theorem tendsto_iff_mem (hw : Function.IsFixedPt F w) :
    Tendsto (fun n : ℕ ↦ F^[n] z) atTop (𝓝 w) ↔ z ∈ boundedSet F := by
  have hw' : w ∈ boundedSet F := by
    apply Metric.isBounded_range_of_tendsto (fun n : ℕ ↦ F^[n] w) (x := w)
    exact tendsto_const_nhds.congr (fun n ↦ (hw.iterate n).eq.symm)
  refine ⟨Metric.isBounded_range_of_tendsto _, fun hz ↦ ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one q.coe_nonneg
    (NNReal.coe_lt_one.mpr hf.lt_one)).mul_const (dist z.1 w.1)
  rw [zero_mul] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ ↦ dist_nonneg) fun n ↦ ?_
  have he := hf.dist_iterate_le hz hw' n
  rw [(hw.iterate n).eq] at he
  exact he

private def preimage (s : S) (u : U) : U :=
  (hf.onto s u).choose

private theorem preimage_spec (s : S) (u : U) : (F (s, hf.preimage s u)).2 = u :=
  (hf.onto s u).choose_spec

private theorem preimage_dist_le (z w : S × U) :
    dist (hf.preimage z.1 z.2) (hf.preimage w.1 w.2) ≤ q * dist z w := by
  have h := hf.vertical (z.1, hf.preimage z.1 z.2) (w.1, hf.preimage w.1 w.2)
  rw [hf.preimage_spec, hf.preimage_spec] at h
  exact h

-- The update uses horizontal data from the preceding time and vertical data
-- from the following time. The horizontal coordinate at time zero is prescribed.
private def update (s : S) (p : ℕ →ᵇ S × U) (n : ℕ) : S × U :=
  (Nat.casesOn n s (fun k ↦ (F (p k)).1), hf.preimage (p n).1 (p (n + 1)).2)

private def transform (s : S) (p : ℕ →ᵇ S × U) : ℕ →ᵇ S × U where
  toFun := hf.update s p
  continuous_toFun := continuous_of_discreteTopology
  map_bounded' := by
    obtain ⟨C, hC⟩ := p.bounded
    apply Metric.isBounded_range_iff.mp
    apply (Metric.isBounded_iff_subset_closedBall ((F (p 0)).1,
      hf.preimage (p 0).1 (p 0).2)).mpr
    refine ⟨max (dist s (F (p 0)).1) (q * C), ?_⟩
    rintro _ ⟨n, rfl⟩
    rw [Metric.mem_closedBall, Prod.dist_eq]
    apply max_le
    · cases n with
      | zero => exact le_max_left _ _
      | succ k =>
        exact (hf.horizontal (p k) (p 0)).trans
          ((mul_le_mul_of_nonneg_left (hC k 0) q.coe_nonneg).trans (le_max_right _ _))
    · exact (hf.preimage_dist_le ((p n).1, (p (n + 1)).2) (p 0)).trans
        ((mul_le_mul_of_nonneg_left (max_le (max_le_iff.mp (hC n 0)).1
          (max_le_iff.mp (hC (n + 1) 0)).2) q.coe_nonneg).trans (le_max_right _ _))

private theorem contracting_transform (s : S) : ContractingWith q (hf.transform s) := by
  refine ⟨hf.lt_one, LipschitzWith.of_dist_le_mul fun p r ↦ ?_⟩
  have hb (n : ℕ) : dist (p n) (r n) ≤ dist p r := dist_coe_le_dist n
  refine dist_le_iff_of_nonempty.mpr fun n ↦ ?_
  rw [Prod.dist_eq]
  apply max_le
  · cases n with
    | zero =>
      change dist s s ≤ _
      rw [dist_self]
      exact mul_nonneg q.coe_nonneg dist_nonneg
    | succ k =>
      exact (hf.horizontal (p k) (r k)).trans (mul_le_mul_of_nonneg_left (hb k) q.coe_nonneg)
  · exact (hf.preimage_dist_le ((p n).1, (p (n + 1)).2) ((r n).1, (r (n + 1)).2)).trans
      (mul_le_mul_of_nonneg_left (max_le (max_le_iff.mp (hb n)).1
        (max_le_iff.mp (hb (n + 1))).2) q.coe_nonneg)

variable [CompleteSpace S] [CompleteSpace U] [Nonempty U]

/-- Every first coordinate extends to a bounded forward orbit. -/
theorem exists_bounded (s : S) : ∃ u, (s, u) ∈ boundedSet F := by
  let : Nonempty S := ⟨s⟩
  let : Nonempty (ℕ →ᵇ S × U) := ⟨BoundedContinuousFunction.const ℕ
    (s, Classical.choice ‹Nonempty U›)⟩
  let h := hf.contracting_transform s
  let p := h.fixedPoint (hf.transform s)
  have heq (n : ℕ) : hf.update s p n = p n :=
    congrArg (fun r : ℕ →ᵇ S × U ↦ r n) h.fixedPoint_isFixedPt
  have h0 : s = (p 0).1 := congrArg Prod.fst (heq 0)
  have hs (n : ℕ) : F (p n) = p (n + 1) := by
    apply Prod.ext
    · have hx := congrArg Prod.fst (heq (n + 1))
      exact hx
    · have hu : hf.preimage (p n).1 (p (n + 1)).2 = (p n).2 := congrArg Prod.snd (heq n)
      have hv := hf.preimage_spec (p n).1 (p (n + 1)).2
      rw [hu] at hv
      exact hv
  have hi (n : ℕ) : F^[n] (p 0) = p n := by
    induction n with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, hs]
  refine ⟨(p 0).2, ?_⟩
  rw [h0, Prod.mk.eta]
  change Bornology.IsBounded (Set.range fun n : ℕ ↦ F^[n] (p 0))
  simp_rw [hi]
  exact p.isBounded_range

/-- The forward-bounded set is exactly a global Lipschitz graph. -/
theorem exists_graph : ∃ g : S → U, LipschitzWith q g ∧
    ∀ z : S × U, z ∈ boundedSet F ↔ z.2 = g z.1 := by
  choose g hg using hf.exists_bounded
  refine ⟨g, LipschitzWith.of_dist_le_mul fun x y ↦ hf.dist_snd_le (hg x) (hg y), ?_⟩
  rintro ⟨s, u⟩
  change (s, u) ∈ boundedSet F ↔ u = g s
  constructor
  · intro hz
    have h : dist u (g s) ≤ q * dist s s := hf.dist_snd_le hz (hg s)
    rw [dist_self, mul_zero] at h
    exact eq_of_dist_eq_zero (h.antisymm dist_nonneg)
  · rintro rfl
    exact hg s

/-- Every nonempty complete cross-contracting system has a unique fixed point. -/
theorem existsUnique_fixedPoint [Nonempty S] : ∃! w, Function.IsFixedPt F w := by
  let G : S × U → S × U := fun p ↦ ((F p).1, hf.preimage p.1 p.2)
  have h : ContractingWith q G :=
    ⟨hf.lt_one, LipschitzWith.of_dist_le_mul fun p r ↦
      max_le (hf.horizontal p r) (hf.preimage_dist_le p r)⟩
  let w := h.fixedPoint G
  have he : G w = w := h.fixedPoint_isFixedPt
  have hw : Function.IsFixedPt F w := by
    apply Prod.ext
    · have h₁ := congrArg Prod.fst he
      exact h₁
    · have h₂ : hf.preimage w.1 w.2 = w.2 := congrArg Prod.snd he
      have hu := hf.preimage_spec w.1 w.2
      rw [h₂] at hu
      exact hu
  refine ⟨w, hw, fun z hz ↦ ?_⟩
  have ht : Tendsto (fun n : ℕ ↦ F^[n] z) atTop (𝓝 z) :=
    tendsto_const_nhds.congr (fun n ↦ (hz.iterate n).eq.symm)
  exact tendsto_nhds_unique ht ((hf.tendsto_iff_mem hw).mpr ((hf.tendsto_iff_mem hz).mp ht))

/-- The stable set of a fixed point is a `q`-Lipschitz graph over the first factor. -/
theorem exists_stableGraph (hw : Function.IsFixedPt F w) :
    ∃ g : S → U, LipschitzWith q g ∧
      ∀ z : S × U, Tendsto (fun n : ℕ ↦ F^[n] z) atTop (𝓝 w) ↔ z.2 = g z.1 := by
  obtain ⟨g, hg, h⟩ := hf.exists_graph
  exact ⟨g, hg, fun z ↦ (hf.tendsto_iff_mem hw).trans (h z)⟩

end IsCrossContracting

section Perturbation

variable {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y] [CompleteSpace Y]
  {a b : ℝ≥0} {A : X → X} {L : Y ≃ Y} {p : X × Y → X × Y}

/-- A product contraction/expansion stays cross-contracting under a Lipschitz
perturbation smaller than the gap `1 - a`. The perturbed vertical maps are proved
onto by solving the fiber equation with the contraction mapping theorem. -/
theorem isCrossContracting_perturbation (hA : LipschitzWith a A)
    (hL : LipschitzWith a L.symm) (hp : LipschitzWith b p) (h : a + b < 1) :
    IsCrossContracting (fun z ↦ (A z.1 + (p z).1, L z.2 + (p z).2)) (a + b) := by
  have ha : (a : ℝ) ≤ 1 := (NNReal.coe_lt_one.mpr (le_self_add.trans_lt h)).le
  have hv (z w : X × Y) : dist (p z).2 (p w).2 ≤ b * dist z w :=
    (max_le_iff.mp (hp.dist_le_mul z w)).2
  refine ⟨h, fun z w ↦ ?_, fun z w ↦ ?_, fun s u ↦ ?_⟩
  · rw [NNReal.coe_add, add_mul]
    exact dist_add_add_le_of_le
      ((hA.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) a.coe_nonneg))
      (max_le_iff.mp (hp.dist_le_mul z w)).1
  · let V (x : X × Y) := L x.2 + (p x).2
    let D := max (dist z.1 w.1) (dist (V z) (V w))
    let M := max D (dist z.2 w.2)
    have hM : dist z w ≤ M := max_le ((le_max_left _ _).trans (le_max_left _ _))
      (le_max_right _ _)
    have hD : 0 ≤ D := dist_nonneg.trans (le_max_left _ _)
    have he (x : X × Y) : L.symm (V x - (p x).2) = x.2 := by
      rw [show V x = L x.2 + (p x).2 by rfl, add_sub_cancel_right, L.symm_apply_apply]
    have hb : dist z.2 w.2 ≤ ((a + b : ℝ≥0) : ℝ) * M := calc
      _ = dist (L.symm (V z - (p z).2)) (L.symm (V w - (p w).2)) := by rw [he, he]
      _ ≤ a * dist (V z - (p z).2) (V w - (p w).2) := hL.dist_le_mul _ _
      _ ≤ a * (M + dist (p z).2 (p w).2) :=
        mul_le_mul_of_nonneg_left
          (dist_sub_sub_le_of_le ((le_max_right _ _).trans (le_max_left _ _)) le_rfl)
          a.coe_nonneg
      _ ≤ a * M + b * M := by
        rw [mul_add]
        exact add_le_add le_rfl ((mul_le_of_le_one_left dist_nonneg ha).trans
          ((hv z w).trans (mul_le_mul_of_nonneg_left hM b.coe_nonneg)))
      _ = _ := by rw [NNReal.coe_add, add_mul]
    have hsmall : dist z.2 w.2 ≤ D := by
      by_contra! hbig
      rw [show M = dist z.2 w.2 from max_eq_right hbig.le] at hb
      exact (mul_lt_of_lt_one_left (hD.trans_lt hbig) (NNReal.coe_lt_one.mpr h)).not_ge hb
    rw [show M = D from max_eq_left hsmall] at hb
    exact hb
  · let G : Y → Y := fun y ↦ L.symm (u - (p (s, y)).2)
    have hg : ContractingWith b G := by
      refine ⟨le_add_self.trans_lt h, LipschitzWith.of_dist_le_mul fun y y' ↦ ?_⟩
      have hb := hv (s, y) (s, y')
      rw [dist_prod_same_left] at hb
      refine (hL.dist_le_mul _ _).trans ((mul_le_of_le_one_left dist_nonneg ha).trans ?_)
      rw [dist_sub_left]
      exact hb
    let y := hg.fixedPoint G
    have hy : L.symm (u - (p (s, y)).2) = y := hg.fixedPoint_isFixedPt
    exact ⟨y, (sub_eq_iff_eq_add.mp (L.symm_apply_eq.mp hy)).symm⟩

end Perturbation

end

end SmoothDynamics.StableGraph
