module

public import Billiards.Encoding

/-!
# Choosing a dyadic encoding before specifying the machine

Only the alphabet, the blank, the state type and the prescribed size of
the section are used in this construction.
-/

@[expose] public section
noncomputable section
namespace Billiards.Coding
open Billiards.Restart Filter
open scoped Topology

variable {A Q : Type}

/-- The scale is a power of two, with enough space for every enlarged
state interval. -/
structure Parameters (A Q : Type) (blank : A) (δ : ℝ) where
  alphabet : Alphabet A
  label : Q ↪ ℕ
  a : ℕ
  b : ℕ
  radix : alphabet.base = 2^b
  zero : (alphabet.digit blank).val = 0
  fits : ∀ q, (4 * ((label q : ℝ) + 1) + 2) * ((2:ℝ)^a)⁻¹ < δ

theorem chooseParameters [Finite A] [Finite Q] (blank : A) {δ : ℝ} (hδ : 0 < δ) :
    Nonempty (Parameters A Q blank δ) := by
  classical
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite Q
  let e := Fintype.equivFin A
  have hw : 0 < Fintype.card A := Fintype.card_pos_iff.mpr ⟨blank⟩
  let z : Fin (Fintype.card A) := ⟨0,hw⟩
  let digits := (e.trans (Equiv.swap (e blank) z)).toEmbedding
  let b := 2 * Fintype.card A
  have hh : b < 2^b := Nat.lt_two_pow_self
  let D : Alphabet A := ⟨Fintype.card A,2^b,digits,by omega,hh.le⟩
  let lab : Q ↪ ℕ := (Fintype.equivFin Q).toEmbedding.trans (Fin.valEmbedding _)
  let C := 4 * (Fintype.card Q : ℝ) + 2
  have hz : Tendsto (fun a : ℕ ↦ C * ((2:ℝ)^a)⁻¹) atTop (𝓝 0) := by
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0:ℝ) ≤ 2⁻¹ by norm_num) (by norm_num)
    simpa only [inv_pow,mul_zero] using hp.const_mul C
  obtain ⟨a,ha⟩ := (hz.eventually (gt_mem_nhds hδ)).exists
  refine ⟨⟨D,lab,a,b,rfl,?_,?_⟩⟩
  · change (Equiv.swap (e blank) z (e blank)).val = 0
    rw [Equiv.swap_apply_left]
    rfl
  · intro q
    have hq : lab q + 1 ≤ Fintype.card Q := ((Fintype.equivFin Q) q).isLt
    have hq' : (lab q : ℝ) + 1 ≤ Fintype.card Q := by exact_mod_cast hq
    apply lt_of_le_of_lt _ (show C * ((2:ℝ)^a)⁻¹ < δ from ha)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold C
    linarith

namespace Parameters
variable {blank : A} {δ : ℝ} (P : Parameters A Q blank δ)

def scale : ℝ := ((2:ℝ)^P.a)⁻¹

theorem pos : 0 < P.scale := by unfold scale; positivity

def slotFor (q : Q) : Beam := stateSlot P.scale P.pos (P.label q)

theorem state_fits (q : Q) : (P.slotFor q).enlarged ⊆ Set.Ioo (-δ) δ := by
  intro x hx
  have hp := P.pos
  have hf : (4 * ((P.label q : ℝ)+1) + 2)*P.scale < δ := P.fits q
  have hn := mul_nonneg (Nat.cast_nonneg (α := ℝ) (P.label q)) hp.le
  have hh := hx.1
  have hk := hx.2
  simp only [slotFor,stateSlot,Beam.lower,Beam.upper] at hh hk
  constructor <;> linarith

theorem fits_height (c : Config Q A) :
    height P.alphabet P.label P.scale c ∈ Set.Ioo (-δ) δ :=
  P.state_fits _ (Beam.mem_enlarged _ (height_state _ _ _ P.pos c))

end Parameters
end Billiards.Coding
