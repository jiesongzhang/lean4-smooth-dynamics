module

public import Billiards.Arithmetic
public import Billiards.OpticsPicard

/-!
# Dyadic pairs and computable meshes

The supremum norm on pairs requires the same precision in each coordinate.
A mesh update can depend on the original discrete input, the index of
the current node and the current pair of dyadic values.
-/

@[expose] public section
namespace Billiards.Effective

abbrev GridPair := Number × Number

noncomputable def unpack (q : GridPair) : Billiards.Optics.Pair := (real q.1, real q.2)

def PairNames {X : Type} [Primcodable X] (u : X → Billiards.Optics.Pair) : Prop :=
  Names (fun x ↦ (u x).1) ∧ Names (fun x ↦ (u x).2)

theorem PairNames.program {X : Type} [Primcodable X] {u : X → Billiards.Optics.Pair}
    (h : PairNames u) :
    ∃ P : X × ℕ → GridPair, Computable P ∧ ∀ x n, ‖unpack (P (x,n)) - u x‖ ≤ step n := by
  obtain ⟨⟨P,hP,eP⟩,⟨Q,hQ,eQ⟩⟩ := h
  refine ⟨fun z ↦ (P z,Q z), hP.pair hQ, ?_⟩
  intro x n
  rw [Prod.norm_def, max_le_iff]
  exact ⟨eP x n, eQ x n⟩

theorem PairNames.of_program {X : Type} [Primcodable X] {u : X → Billiards.Optics.Pair}
    (P : X × ℕ → GridPair) (hp : Computable P)
    (he : ∀ x n, ‖unpack (P (x,n)) - u x‖ ≤ step n) : PairNames u := by
  simp only [Prod.norm_def, max_le_iff] at he
  exact ⟨⟨fun z ↦ (P z).1, Computable.fst.comp hp, fun x n ↦ (he x n).1⟩,
    ⟨fun z ↦ (P z).2, Computable.snd.comp hp, fun x n ↦ (he x n).2⟩⟩

def iteratePairs {X : Type} (start : X → GridPair) (next : X × ℕ × GridPair → GridPair)
    (x : X) : ℕ → GridPair
  | 0 => start x
  | i+1 => next (x,i,iteratePairs start next x i)

theorem iteratePairs_comp {X : Type} [Primcodable X] {start : X → GridPair}
    {next : X × ℕ × GridPair → GridPair} {n : X → ℕ}
    (h : Computable start) (k : Computable next) (l : Computable n) :
    Computable (fun x ↦ iteratePairs start next x (n x)) := by
  have update : Computable₂ (fun x : X ↦ fun v : ℕ × GridPair ↦ next (x,v)) :=
    k.to₂
  apply (Computable.nat_rec l h update).of_eq
  intro x
  induction n x with
  | zero => rfl
  | succ i ih => simp only [ih, iteratePairs]

end Billiards.Effective
