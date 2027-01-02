module

public import Billiards.FiniteSum
public import Billiards.EuclideanLength
public import Billiards.RestartFlowInstalled

/-!
# Computing the return time from one polygon on each branch

Constancy on the entire beam reduces this problem to the numerical
evaluation of the vertices for parameter zero. Both the branch and the
requested precision vary. The statement makes its remaining numerical
input explicit.
-/

@[expose] public section
noncomputable section
namespace Billiards.Flow
open Optics Entropy Coding Effective

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {f : Frame E} {S : Type} [Primcodable S] {P : S → ℕ → E}

/-- The two dyadic algorithms have a common discrete index type.
Only the values at integer vertices are queried. -/
structure VertexNames (f : Frame E) (P : S → ℕ → E) : Prop where
  horizontal : Names (fun z : S × ℕ ↦ X f (P z.1 z.2))
  vertical : Names (fun z : S × ℕ ↦ Y f (P z.1 z.2))

theorem VertexNames.lengths (h : VertexNames f P) (hf : Full f) :
    Names (fun z : S × ℕ ↦ leg (P z.1) z.2) := by
  have hs : Computable (fun z : S × ℕ ↦ (z.1,z.2+1)) :=
    Computable.fst.pair (Computable.succ.comp Computable.snd)
  have hx := (h.horizontal.reindex hs).sub h.horizontal
  have hy := (h.vertical.reindex hs).sub h.vertical
  have he (p q : E) : f.coord (X f p-X f q) (Y f p-Y f q) = p-q := by
    rw [Frame.coord,sub_smul,sub_smul,← add_sub_add_comm]
    exact congrArg₂ (· - ·) (hf p).symm (hf q).symm
  simpa only [he,leg] using Names.length f hx hy

theorem VertexNames.time (h : VertexNames f P) (hf : Full f)
    {n : S → ℕ} (hn : Computable n) :
    Names (fun z ↦ duration f (P z) (n z)) := by
  have hs : Names (fun z ↦ subtotal (P z) (n z)) := (h.lengths hf).sum hn
  have h₀ : Names (fun z ↦ X f (P z 0)) :=
    h.horizontal.reindex (Computable.id.pair (Computable.const 0))
  have h₁ : Names (fun z ↦ X f (P z (n z))) :=
    h.horizontal.reindex (Computable.id.pair hn)
  have he (z : S) : duration f (P z) (n z) =
      subtotal (P z) (n z) + (X f (P z (n z)) - X f (P z 0)) := by
    unfold duration entryTime exitTime
    ring
  simp only [he]
  exact hs.add (h₁.sub h₀)

theorem Family.computable_time {I : Type} {O : Oval E} {δ : ℝ} {W : Matching I}
    (F : Family O f δ W) (hf : Full f) (a : S → I)
    (hn : Computable (fun z ↦ F.n (a z)))
    (hp : VertexNames f (fun z ↦ F.path (a z) 0)) :
    Names (fun z ↦ F.time (a z)) ∧
    ∀ z : S, ∀ x ∈ Set.Icc (0:ℝ) 1,
      duration f (F.path (a z) x) (F.n (a z)) = F.time (a z) :=
  ⟨hp.time hf hn,fun _ _ hx ↦ F.constant _ _ hx⟩

end Billiards.Flow
