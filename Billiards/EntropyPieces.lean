module

public import Billiards.EntropyTape

/-! # Incomplete blocks at the ends of a collision string

Recording the first and last L entries of a fragment always suffices. Even
if the fragment is internal to a very long block, each of its remaining
entries is then also at least L places from the ends of that block.
The parity of the starting index selects the correct alternating phase.
-/

@[expose] public section

namespace Billiards.Entropy

open Billiards.Restart

variable {Q A : Type} {X : Type*}

/-- A fragment of a single block. Truncation beyond the block is harmless. -/
structure Piece (Q A : Type) where
  source : Config Q A
  start : ℕ
  size : ℕ

def Piece.word (p : Piece Q A) (B : Config Q A → List X) : List X :=
  ((B p.source).drop p.start).take p.size

variable {B : Config Q A → List X} {p q : Piece Q A}

theorem Piece.inside (p : Piece Q A) (B : Config Q A → List X)
    {i : ℕ} (hi : i < (p.word B).length) :
    p.start + i < (B p.source).length := by
  simp only [word, List.length_take, List.length_drop] at hi
  omega

theorem Piece.get_eq (p : Piece Q A) (B : Config Q A → List X)
    {i : ℕ} (hi : i < (p.word B).length) :
    (p.word B)[i] = (B p.source)[p.start + i]'(p.inside B hi) := by
  simp only [word, List.getElem_take, List.getElem_drop]

theorem Piece.in_block (p : Piece Q A) (B : Config Q A → List X)
    {i : ℕ} (hi : i < (p.word B).length) :
    (p.word B)[i] ∈ B p.source := by
  rw [p.get_eq B hi]
  exact List.getElem_mem _

def parity (i : ℕ) : Fin 2 := ⟨i % 2, by omega⟩

theorem parity_shift {s t : ℕ} (h : parity s = parity t) (i : ℕ) :
    parity (s+i) = parity (t+i) := by
  have h' : s % 2 = t % 2 := congrArg Fin.val h
  apply Fin.ext
  change (s + i) % 2 = (t + i) % 2
  rw [Nat.add_mod, Nat.add_mod t, h']

/-- The count grows only linearly in n at fixed endpoint resolution. -/
abbrev PieceRecord (n L r : ℕ) :=
  Fin (n + 1) × Fin 2 × (Fin L → Option (Fin r)) × (Fin L → Option (Fin r))

def pieceRecord (B : Config Q A → List X) (n L : ℕ) {r : ℕ} (color : X → Fin r)
    (p : Piece Q A) : PieceRecord n L r :=
  let u := p.word B
  (clip n u.length, parity p.start, fun i => u[i.val]?.map color,
    fun i => u[u.length - 1 - i.val]?.map color)

variable [MetricSpace X]

/-- Uniform approximation by a period-two orbit outside fixed end regions. -/
def Middle (B : Config Q A → List X) (z : Fin 2 → X) (δ : ℝ) (L : ℕ) : Prop :=
  ∀ (c : Config Q A) (i : ℕ) (hi : i < (B c).length),
    L ≤ i → i + L < (B c).length → dist (B c)[i] (z (parity i)) < δ

theorem Middle.piece {z : Fin 2 → X} {δ : ℝ} {L : ℕ} (h : Middle B z δ L)
    {i : ℕ} (hi : i < (p.word B).length)
    (left : L ≤ i) (right : i + L < (p.word B).length) :
    dist (p.word B)[i] (z (parity (p.start + i))) < δ := by
  rw [p.get_eq B hi]
  apply h
  · omega
  · have := p.inside B right
    omega

def FineOnBlocks (B : Config Q A → List X) {r : ℕ} (color : X → Fin r) (ε : ℝ) : Prop :=
  ∀ (c d : Config Q A) (x y : X), x ∈ B c → y ∈ B d → color x = color y → dist x y < ε

omit [MetricSpace X] in
private theorem read_color {u v : List X} {r i : ℕ} {color : X → Fin r}
    (hu : i < u.length) (hv : i < v.length)
    (h : u[i]?.map color = v[i]?.map color) : color u[i] = color v[i] := by
  simpa only [List.getElem?_eq_getElem hu, List.getElem?_eq_getElem hv,
    Option.map_some, Option.some.injEq] using h

/-- Two records determine close fragments, including ones that never
encounter a side mirror. -/
theorem pieceRecord_related {n L r : ℕ} {ε : ℝ} {z : Fin 2 → X} {color : X → Fin r}
    (fine : FineOnBlocks B color ε) (middle : Middle B z (ε / 2) L)
    (hp : (p.word B).length ≤ n) (hq : (q.word B).length ≤ n)
    (h : pieceRecord B n L color p = pieceRecord B n L color q) :
    List.Forall₂ (fun x y => dist x y < ε) (p.word B) (q.word B) := by
  simp only [pieceRecord, Prod.mk.injEq] at h
  obtain ⟨hlen, hpar, hstart, hend⟩ := h
  have eq := clip_eq hp hq hlen
  apply List.forall₂_of_length_eq_of_get eq
  intro i hi hj
  change dist (p.word B)[i] (q.word B)[i] < ε
  by_cases left : i < L
  · apply fine _ _ _ _ (p.in_block B hi) (q.in_block B hj)
    exact read_color hi hj (congrFun hstart ⟨i, left⟩)
  by_cases right : i + L < (p.word B).length
  · have a := middle.piece hi (by omega) right
    have b := middle.piece hj (by omega) (by omega)
    rw [parity_shift hpar i] at a
    rw [dist_comm] at b
    exact (dist_triangle _ (z (parity (q.start + i))) _).trans_lt (by linarith)
  · apply fine _ _ _ _ (p.in_block B hi) (q.in_block B hj)
    let j : Fin L := ⟨(p.word B).length - 1 - i, by omega⟩
    have hp' : (p.word B).length - 1 - j.val = i := by dsimp [j]; omega
    have hq' : (q.word B).length - 1 - j.val = i := by dsimp [j]; omega
    have hc := congrFun hend j
    rw [hp', hq'] at hc
    exact read_color hi hj hc

/-- Obtain finite endpoint colors by compactness. No condition is put on
the collision map outside the collision region used by the simulation. -/
theorem colors_of_compact {K : Set X} (compact : IsCompact K)
    (inside : ∀ c, ∀ x ∈ B c, x ∈ K) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℕ, ∃ color : X → Fin r, FineOnBlocks B color ε := by
  classical
  obtain ⟨s, cover⟩ := compact.elim_finite_subcover
    (fun x : X => Metric.ball x (ε / 2)) (fun _ => Metric.isOpen_ball)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (by positivity)⟩)
  have rep : ∀ x : K, ∃ y : ↥s, dist x.val y.val < ε / 2 := by
    intro x
    obtain ⟨y, hy⟩ := Set.mem_iUnion.mp (cover x.property)
    obtain ⟨ys, hd⟩ := Set.mem_iUnion.mp hy
    exact ⟨⟨y, ys⟩, hd⟩
  choose f hf using rep
  let g : X → Option ↥s := fun x => if hx : x ∈ K then some (f ⟨x, hx⟩) else none
  refine ⟨_, fun x => Fintype.equivFin (Option ↥s) (g x), ?_⟩
  intro c d x y hx hy he
  have xK := inside c x hx
  have yK := inside d y hy
  have h : g x = g y := (Fintype.equivFin (Option ↥s)).injective he
  have heq : f ⟨x, xK⟩ = f ⟨y, yK⟩ := by simpa [g, xK, yK] using h
  have a : dist x (f ⟨x, xK⟩).val < ε / 2 := hf ⟨x, xK⟩
  have b : dist y (f ⟨y, yK⟩).val < ε / 2 := hf ⟨y, yK⟩
  rw [heq] at a
  rw [dist_comm] at b
  exact (dist_triangle _ (f ⟨y, yK⟩).val _).trans_lt (by linarith)

end Billiards.Entropy
