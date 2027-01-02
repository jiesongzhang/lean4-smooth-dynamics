module

public import Billiards.EntropyOrbit
public import Billiards.EntropyCount
public import Billiards.EntropyGrowth

/-! # Orbit covers assembled from the two ends and complete returns -/

@[expose] public section

namespace Billiards.Entropy.ReturnData

open Billiards.Restart

variable {Q A : Type} {X : Type*} [MetricSpace X] {T : Table Q A}
  {F : X → X} (D : ReturnData T F)

/-- A fixed central tape window controls whole blocks of matching instructions. -/
def LocalControl (ε : ℝ) (L : ℕ) : Prop :=
  ∀ u v, Same (fun k => k.natAbs ≤ L) u v →
    Same (fun k => k.natAbs ≤ L) (T.step u) (T.step v) →
    List.Forall₂ (fun x y => dist x y < ε) (D.block u) (D.block v)

/-- Being far from the ends of one block brings its collisions near
the two phases of a fixed period-two orbit. -/
def Alternating : Prop :=
  ∃ z : Fin 2 → X, ∀ δ : ℝ, 0 < δ → ∃ P : ℕ, Middle D.block z δ P

variable [Fintype Q] [Fintype A]

theorem coded_cube_bound (compact : IsCompact (closure D.coded))
    (alt : D.Alternating) (control : ∀ ε : ℝ, 0 < ε → ∃ L, D.LocalControl ε L) :
    CubeBound F D.coded := by
  intro ε hε
  obtain ⟨L, one⟩ := control ε hε
  obtain ⟨z, hz⟩ := alt
  obtain ⟨P, middle⟩ := hz (ε / 2) (by positivity)
  obtain ⟨r, color, fine⟩ := colors_of_compact (B := D.block) compact
    (fun c x hx => subset_closure (D.block_mem c x hx)) hε
  obtain ⟨B, hB, count⟩ := record_growth Q A L P r
  refine ⟨B, hB, fun m hm => ?_⟩
  choose p q c l eq using (fun x : D.coded => D.decompose x.val x.property (m ^ 3))
  have lengths (x : D.coded) :
      ((p x).word D.block).length ≤ m ^ 3 ∧
      (complete T D.block (c x) (l x)).length ≤ m ^ 3 ∧
      ((q x).word D.block).length ≤ m ^ 3 := by
    have h := congrArg List.length (eq x)
    rw [orbitWord_length, List.length_append, List.length_append] at h
    omega
  let tag : D.coded → FullRecord Q A m L P r := fun x =>
    (pieceRecord D.block (m ^ 3) P color (p x), blockRecord m L (l x) (c x),
      pieceRecord D.block (m ^ 3) P color (q x))
  apply hasRecords_of_fintype tag (count m hm)
  intro x y heq
  simp only [tag, Prod.mk.injEq] at heq
  obtain ⟨hleft, hblocks, hright⟩ := heq
  apply orbitWord_close
  rw [eq x, eq y]
  exact List.rel_append (List.rel_append
    (pieceRecord_related fine middle (lengths x).1 (lengths y).1 hleft)
    (blockRecord_related D.block_cost one (lengths x).2.1 (lengths y).2.1 hblocks))
    (pieceRecord_related fine middle (lengths x).2.2 (lengths y).2.2 hright)

theorem on_closure (hF : ContinuousOn F (closure D.coded)) (compact : IsCompact (closure D.coded))
    (alt : D.Alternating) (control : ∀ ε : ℝ, 0 < ε → ∃ L, D.LocalControl ε L) :
    CubeBound F (closure D.coded) :=
  (D.coded_cube_bound compact alt control).on_closure hF D.invariant

theorem entropy_of_control (hF : ContinuousOn F (closure D.coded)) (compact : IsCompact (closure D.coded))
    (alt : D.Alternating) (control : ∀ ε : ℝ, 0 < ε → ∃ L, D.LocalControl ε L)
    (c : Config Q A) : Dynamics.coverEntropy F (closure D.coded) = 0 := by
  apply (D.on_closure hF compact alt control).zero_entropy
  · exact ⟨D.entry c, subset_closure (D.entry_mem c)⟩
  · exact D.invariant.closure_of_continuousOn hF

end Billiards.Entropy.ReturnData
