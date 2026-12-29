module

public import PesinBridge.Tube
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Truncated distance to a set along backward tubes

The distance is capped to remain finite even if the point belongs to no
tube based in the given set. It is Lipschitz along tubes. Measurability
for compact sets of centers follows by testing rational radii and
projecting the closed tube relation.
-/

@[expose] public section

open Set

namespace InvariantGraphs

variable {X : Type*} [MetricSpace X] {f : X ≃ X} {t R δ r : ℝ} {x y z : X} {A : Set X}

/-- Reversing the two points does not change the required tube radius. -/
theorem tube_symm (hy : y ∈ Tube f t δ x) : x ∈ Tube f t δ y := by
  intro i
  rw [dist_comm]
  exact hy i

/-- Tube radii add under concatenation. -/
theorem tube_add (hy : y ∈ Tube f t δ x) (hz : z ∈ Tube f t r y) :
    z ∈ Tube f t (δ + r) x := by
  intro i
  rw [add_mul]
  exact (dist_triangle _ _ _).trans (add_le_add (hy i) (hz i))

/-- Increasing the radius enlarges the tube. -/
theorem tube_mono (h : δ ≤ r) : Tube f t δ x ⊆ Tube f t r x :=
  fun _ hy i => (hy i).trans (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le)

/-- Distance to a set of centers in the backward tube metric, truncated
at four times the reference scale (or zero if this scale is negative). -/
noncomputable def tubeDist (f : X ≃ X) (t R : ℝ) (A : Set X) (x : X) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧ (4 * R ≤ r ∨ ∃ u ∈ A, x ∈ Tube f t r u)}

private theorem tubeRadii_nonempty :
    {r : ℝ | 0 ≤ r ∧ (4 * R ≤ r ∨ ∃ u ∈ A, x ∈ Tube f t r u)}.Nonempty :=
  ⟨max 0 (4 * R), le_max_left _ _, Or.inl (le_max_right _ _)⟩

private theorem tubeDist_le_of_radius (hr : 0 ≤ r)
    (hx : 4 * R ≤ r ∨ ∃ u ∈ A, x ∈ Tube f t r u) :
    tubeDist f t R A x ≤ r :=
  csInf_le ⟨0, fun _ hs => hs.1⟩ ⟨hr, hx⟩

theorem tubeDist_nonneg : 0 ≤ tubeDist f t R A x :=
  le_csInf tubeRadii_nonempty fun _ hs => hs.1

theorem tubeDist_le_zero (hx : x ∈ A) : tubeDist f t R A x ≤ 0 :=
  tubeDist_le_of_radius le_rfl (Or.inr ⟨x, hx, fun i => by simp⟩)

theorem tubeDist_le_of_mem (hx : x ∈ Tube f t r y) (hy : y ∈ A) :
    tubeDist f t R A x ≤ r := by
  have hd : dist y x ≤ r := by simpa using hx 0
  exact tubeDist_le_of_radius (dist_nonneg.trans hd) (Or.inr ⟨y, hy, hx⟩)

/-- Strict sublevels below the truncation admit a witnessing center. -/
theorem exists_center_of_tubeDist_lt (hr : r < 4 * R) (hx : tubeDist f t R A x < r) :
    ∃ u ∈ A, x ∈ Tube f t r u := by
  obtain ⟨s, ⟨_, hs⟩, hsr⟩ := exists_lt_of_csInf_lt tubeRadii_nonempty hx
  obtain ⟨u, hu, hx'⟩ := hs.resolve_left (hsr.trans hr).not_ge
  exact ⟨u, hu, tube_mono hsr.le hx'⟩

private theorem tubeDist_sub_le (hδ : 0 ≤ δ) (hy : y ∈ Tube f t δ x) :
    tubeDist f t R A y - tubeDist f t R A x ≤ δ := by
  rw [sub_le_comm]
  refine le_csInf tubeRadii_nonempty ?_
  rintro r ⟨hr, h⟩
  apply sub_le_iff_le_add.mpr
  apply tubeDist_le_of_radius (add_nonneg hr hδ)
  rcases h with h | ⟨u, hu, hxu⟩
  · exact Or.inl (h.trans (le_add_of_nonneg_right hδ))
  · exact Or.inr ⟨u, hu, tube_add hxu hy⟩

/-- The truncated distance has oscillation at most the tube radius. -/
theorem abs_tubeDist_sub_le (hδ : 0 ≤ δ) (hy : y ∈ Tube f t δ x) :
    |tubeDist f t R A x - tubeDist f t R A y| ≤ δ :=
  abs_sub_le_iff.mpr ⟨tubeDist_sub_le hδ (tube_symm hy), tubeDist_sub_le hδ hy⟩

/-- A fixed radius and a compact set of centers determine a closed set
of points. The ambient space may be noncompact. -/
theorem isClosed_tube_union (hi : Continuous f.symm) (hA : IsCompact A) (t r : ℝ) :
    IsClosed {x | ∃ u ∈ A, x ∈ Tube f t r u} := by
  let : CompactSpace A := isCompact_iff_compactSpace.mp hA
  have hc : IsClosed {p : A × X | p.2 ∈ Tube f t r p.1.val} :=
    (isClosed_tube hi t r).preimage
      (show Continuous (fun p : A × X => (p.1.val, p.2)) by fun_prop)
  convert isClosedMap_snd_of_compactSpace _ hc using 1
  ext x
  constructor
  · rintro ⟨u, hu, hx⟩
    exact ⟨(⟨u, hu⟩, x), hx, rfl⟩
  · rintro ⟨⟨u, y⟩, hy, rfl⟩
    exact ⟨u, u.property, hy⟩

/-- No measurable choice of a center is required. -/
theorem measurable_tubeDist [MeasurableSpace X] [BorelSpace X]
    (hi : Continuous f.symm) (hA : IsCompact A) (t R : ℝ) :
    Measurable (tubeDist f t R A) := by
  apply measurable_of_Iio
  intro b
  have he : tubeDist f t R A ⁻¹' Iio b =
      ⋃ q : ℚ, {x | (q : ℝ) < b ∧ 0 ≤ (q : ℝ) ∧
        (4 * R ≤ (q : ℝ) ∨ ∃ u ∈ A, x ∈ Tube f t q u)} := by
    ext x
    rw [mem_preimage, mem_Iio, mem_iUnion]
    constructor
    · intro hx
      obtain ⟨r, ⟨hr, h⟩, hrb⟩ := exists_lt_of_csInf_lt tubeRadii_nonempty hx
      obtain ⟨q, hq, hqb⟩ := exists_rat_btwn hrb
      refine ⟨q, hqb, hr.trans hq.le, ?_⟩
      rcases h with h | ⟨u, hu, hxu⟩
      · exact Or.inl (h.trans hq.le)
      · exact Or.inr ⟨u, hu, tube_mono hq.le hxu⟩
    · rintro ⟨q, hqb, hq, h⟩
      exact (tubeDist_le_of_radius hq h).trans_lt hqb
  rw [he]
  refine MeasurableSet.iUnion fun q => ?_
  exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
    ((MeasurableSet.const _).union (isClosed_tube_union hi hA t q).measurableSet))

end InvariantGraphs
