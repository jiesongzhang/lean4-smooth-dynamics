module

public import Billiards.ReferenceClock

/-!
# The matched windows from the numerical tape data

Both cylinders use the length specified by the old head position.
In the target window the state, slot, and tape are those after the
transition, while this cylinder length stays unchanged.
-/

@[expose] public section
noncomputable section

namespace Billiards.Entropy
open Coding Restart Billiards.Effective Optics

variable {X : Type} [Primcodable X] {A Q : Type} {blank : A} {δ : ℝ}
  {P : Parameters A Q blank δ} {c : X → Config Q A}

structure Readable (P : Parameters A Q blank δ) (c : X → Config Q A) : Prop where
  head : Computable (fun x ↦ idx (c x).head)
  state : Computable (fun x ↦ P.label (c x).state)
  digit : Computable (fun z : X × ℕ ↦ (P.alphabet.digit ((c z.1).tape (cell z.2))).val)

theorem Readable.prefix (h : Readable P c) {n : X → ℕ} (hn : Computable n) :
    Names (fun x ↦ P.alphabet.left (c x).tape (n x)) := by
  let q (x : X) := prefixCode P.alphabet (c x).tape P.b (n x)
  have hp : Computable (fun x ↦ (q x).pack) :=
    Coding.Effective.prefixCode_computable P.alphabet P.b (fun x ↦ (c x).tape) h.digit hn
  have hc : Names (fun x ↦ real ((q x).num,0,(q x).exp)) :=
    Names.dyadic ((Computable.fst.comp hp).pair
      ((Computable.const 0).pair (Computable.snd.comp hp)))
  have hv (x : X) : real ((q x).num,0,(q x).exp) = P.alphabet.left (c x).tape (n x) := by
    rw [← prefixCode_correct P.alphabet (c x).tape P.radix (n x)]
    simp [real,q,Binary.val]
  simp only [hv] at hc
  exact hc

theorem Readable.offset (h : Readable P c) {n : X → ℕ} (hn : Computable n) :
    Names (fun x ↦ (beam P.alphabet P.label P.scale P.pos (c x) (n x)).left) := by
  have hf : Names (fun _ : X ↦ (4:ℝ)) := by
    simpa using (Rational.QVal.const (X := X) 4).names
  have hr : Names (fun _ : X ↦ P.scale) := step_names (Computable.const P.a)
  have hs := step_names (Primrec.nat_mul.to_comp.comp (Computable.const 2)
    (Computable.succ.comp h.head))
  have he (m : ℕ) : Billiards.Effective.step (2*m) = (1/4:ℝ)^m := by
    rw [Billiards.Effective.step,pow_mul,← inv_pow,show ((2:ℝ)^2)⁻¹ = 1/4 by norm_num]
  simp only [he] at hs
  have hq := (hf.multiply ((nat_names h.state).add Names.one)).multiply hr
  exact (hq.add (hr.multiply hs)).add ((hr.multiply hs).multiply (h.prefix hn))

theorem Readable.width (h : Readable P c) {n : X → ℕ} (hn : Computable n) :
    Names (fun x ↦ (beam P.alphabet P.label P.scale P.pos (c x) (n x)).width) := by
  have add := Primrec.nat_add.to_comp
  have mul := Primrec.nat_mul.to_comp
  have he (x : X) := beam_width P.alphabet P.label P.pos (a := P.a) rfl P.radix (c x) (n x)
  simp only [he]
  exact step_names (add.comp (add.comp (Computable.const P.a)
    (mul.comp (Computable.const P.b) hn))
    (mul.comp (Computable.const 2) (Computable.succ.comp h.head)))

namespace BeamChain
variable {T : Table Q A} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {f : Frame E} (S : BeamChain T δ blank f)

def offsets (c : Config Q A) : Optics.Pair :=
  ((S.beams.src (address c)).left,(S.beams.dst (address c)).left)

def widths (c : Config Q A) : Optics.Pair :=
  ((S.beams.src (address c)).width,(S.beams.dst (address c)).width)

theorem matched_names (h : Readable S.P c) (k : Readable S.P (fun x ↦ T.step (c x))) :
    PairNames (fun x ↦ S.offsets (c x)) ∧ PairNames (fun x ↦ S.widths (c x)) := by
  have n := Computable.succ.comp h.head
  simp only [offsets,widths,beams,matching,source_eq,target_eq]
  exact ⟨⟨h.offset n,k.offset n⟩,⟨h.width n,k.width n⟩⟩

variable [CompleteSpace E] {r : ℚ} {O : Oval E}
  {hr : |(r:ℝ)| ≤ (1:ℝ)/1024} {L R : ℝ → ℝ}

theorem clock_from_tapes (H : Installed S.sides O) (route : S.Routing)
    (h : Readable S.P c) (k : Readable S.P (fun x ↦ T.step (c x)))
    (er : S.sides.radius = (r:ℝ)) (ref : f.Reference hr L R)
    (I : X → SmallBeams) (ha : ∀ x, (I x).a = S.offsets (c x))
    (hl : ∀ x, S.sides.L ((S.beams.src (address (c x))).point 0) =
      f.coord (L (I x).a.1) (I x).a.1)
    (hu : ∀ x, S.sides.R ((S.beams.dst (address (c x))).point 0) =
      f.coord (R (I x).a.2) (I x).a.2) :
    Names (fun x ↦ (S.returnFamily H H.height_bound route).time (address (c x))) := by
  have hn : PairNames (fun x ↦ (I x).a) := by
    simp only [ha]
    exact (S.matched_names h k).1
  exact S.clock_from_offsets H route c h.head k.head er ref I hn hl hu

end BeamChain
end Billiards.Entropy
