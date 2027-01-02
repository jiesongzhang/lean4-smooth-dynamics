module

public import Billiards.ReferenceClock
public import Billiards.Universal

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

namespace Readable

theorem initial (U : UniversalReduction.Input)
    (D : Parameters U.machine.A U.machine.Q U.machine.blank δ) :
    Readable D (fun x : Compiler.Program × ℕ ↦ U.machine.start x.1 x.2) :=
  ⟨Computable.const (idx 0),Computable.const (D.label U.machine.source),
    (U.lookup (fun a ↦ (D.alphabet.digit a).val)).to_comp⟩

/- One finite instruction preserves numerical access to the tape. -/
private theorem lookup {Y : Type} [Finite Y] (code : Y → ℕ × ℕ)
    (hinj : Function.Injective code) (v : Y → ℕ) :
    ∃ F : ℕ × ℕ → ℕ, Primrec F ∧ ∀ y, F (code y) = v y := by
  classical
  let _ := Fintype.ofFinite Y
  have aux : ∀ s : Finset Y, ∃ F : ℕ × ℕ → ℕ, Primrec F ∧ ∀ y ∈ s, F (code y) = v y := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨_,Primrec.const 0,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨F,hF,hv⟩ := ih
      refine ⟨fun z ↦ if z = code i then v i else F z,
        Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const (code i))) (Primrec.const _) hF,?_⟩
      intro y hy
      by_cases h : y = i
      · subst y
        simp
      · simp only [ite_eq_right (hinj.ne h)]
        exact hv y ((Finset.mem_insert.mp hy).resolve_left h)
  obtain ⟨F,hF,he⟩ := aux Finset.univ
  exact ⟨F,hF,fun y ↦ he y (Finset.mem_univ y)⟩

private def moveIndex (z : ℕ × ℕ) : ℕ :=
  if z.2 = 1 then z.1 else
  if z.2 = 0 then
    if z.1 = 0 then 1 else if z.1 % 2 = 0 then z.1 - 2 else z.1 + 2
  else if z.1 % 2 = 0 then z.1 + 2 else z.1 - 2

private theorem moveIndex_prim : Primrec moveIndex := by
  have hf : Primrec (fun z : ℕ × ℕ ↦ z.1) := Primrec.fst
  have hs : Primrec (fun z : ℕ × ℕ ↦ z.2) := Primrec.snd
  have even := Primrec.eq.comp (Primrec.nat_mod.comp hf (Primrec.const 2)) (Primrec.const 0)
  have up := Primrec.nat_add.comp hf (Primrec.const 2)
  have down := Primrec.nat_sub.comp hf (Primrec.const 2)
  exact Primrec.ite (Primrec.eq.comp hs (Primrec.const 1)) hf
    (Primrec.ite (Primrec.eq.comp hs (Primrec.const 0))
      (Primrec.ite (Primrec.eq.comp hf (Primrec.const 0)) (Primrec.const 1)
        (Primrec.ite even down up)) (Primrec.ite even up down))

set_option maxHeartbeats 600000 in
private theorem moveIndex_eq (k u : ℤ) (h : |u| ≤ 1) :
    moveIndex (idx k,(u+1).toNat) = idx (k+u) := by
  have b := abs_le.mp h
  unfold moveIndex idx
  split_ifs <;> omega

private def readAfter (z : (ℕ × ℕ) × ℕ × ℕ) : ℕ :=
  if z.1.1 = z.1.2 then z.2.1 else z.2.2

private theorem readAfter_prim : Primrec readAfter :=
  Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst))
    (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)

variable [Finite Q] [Finite A]

theorem instruction (h : Readable P c) (v : Q × A → ℕ) :
    Computable (fun x ↦ v ((c x).state,(c x).tape (c x).head)) := by
  let code (y : Q × A) := (P.label y.1,(P.alphabet.digit y.2).val)
  have he : Function.Injective code := by
    intro y z hy
    exact Prod.ext (P.label.injective (congrArg Prod.fst hy))
      (P.alphabet.digit.injective (Fin.ext (congrArg Prod.snd hy)))
  obtain ⟨F,hF,hv⟩ := lookup code he v
  have hk := h.digit.comp (Computable.id.pair h.head)
  have ht : Computable (fun x ↦ (P.alphabet.digit ((c x).tape (c x).head)).val) := by
    simpa only [cell_idx,id_eq] using hk
  apply (hF.to_comp.comp (h.state.pair ht)).of_eq
  intro x
  exact hv ((c x).state,(c x).tape (c x).head)

theorem after (h : Readable P c) (T : Table Q A) :
    Readable P (fun x ↦ T.step (c x)) := by
  have hm := h.instruction (fun y ↦ (T.move (T.pair y).1 + 1).toNat)
  have hw := h.instruction (fun y ↦ (P.alphabet.digit (T.pair y).2).val)
  refine ⟨?_,h.instruction (fun y ↦ P.label (T.pair y).1),?_⟩
  · apply (moveIndex_prim.to_comp.comp (h.head.pair hm)).of_eq
    intro x
    exact moveIndex_eq _ _ (T.unitMove _)
  · have hp : Computable (fun z : X × ℕ ↦ (z.2,idx (c z.1).head)) :=
      Computable.snd.pair (h.head.comp Computable.fst)
    apply (readAfter_prim.to_comp.comp (hp.pair ((hw.comp Computable.fst).pair h.digit))).of_eq
    intro z
    have e : cell z.2 = (c z.1).head ↔ z.2 = idx (c z.1).head := by
      constructor
      · intro eq
        rw [← eq,idx_cell]
      · intro eq
        rw [eq,cell_idx]
    simp only [Table.step,write,e,readAfter]
    split <;> rfl

end Readable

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

theorem clock_from_tapes [Finite Q] [Finite A] (H : Installed S.sides O) (route : S.Routing)
    (h : Readable S.P c)
    (er : S.sides.radius = (r:ℝ)) (ref : f.Reference hr L R)
    (I : X → SmallBeams) (ha : ∀ x, (I x).a = S.offsets (c x))
    (hl : ∀ x, S.sides.L ((S.beams.src (address (c x))).point 0) =
      f.coord (L (I x).a.1) (I x).a.1)
    (hu : ∀ x, S.sides.R ((S.beams.dst (address (c x))).point 0) =
      f.coord (R (I x).a.2) (I x).a.2) :
    Names (fun x ↦ (S.returnFamily H H.height_bound route).time (address (c x))) := by
  have k := h.after T
  have hn : PairNames (fun x ↦ (I x).a) := by
    simp only [ha]
    exact (S.matched_names h k).1
  exact S.clock_from_offsets H route c h.head k.head er ref I hn hl hu

end BeamChain
end Billiards.Entropy
