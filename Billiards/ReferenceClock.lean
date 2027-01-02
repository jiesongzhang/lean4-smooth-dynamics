module

public import Billiards.InstalledClock
public import Billiards.OpticsLocal

/-!
# Reference values, numerical windows and the clock

A reference is specified by a differential equation and two values
at zero. One fixed diagonal beam is sufficient to compute either graph
at every offset allowed in the small-beam construction. This removes the
two horizontal coordinates from the numerical inputs to the clock.
-/

@[expose] public section
noncomputable section

namespace Billiards.Optics.Frame.Reference
open Billiards.Effective Set

def probe : SmallBeams where
  a := (0,0)
  b := (1/4096,1/4096)
  ha := by norm_num [Prod.norm_def]
  hb := by norm_num [Prod.norm_def,Real.norm_eq_abs]
  left_pos := by norm_num
  right_pos := by norm_num

variable {X : Type} [Primcodable X]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : Frame E} {r : ℚ} {hr : |(r:ℝ)| ≤ (1:ℝ)/1024}
    {L R : ℝ → ℝ} (h : f.Reference hr L R)

theorem probe_numerical : Window.Numerical (fun _ : X ↦ h.window probe) := by
  have hz : Names (fun _ : X ↦ (0:ℝ)) := by
    simpa using (Rational.QVal.const (X := X) 0).names
  have hw : Names (fun _ : X ↦ (1:ℝ)/4096) := by
    simpa using (Rational.QVal.const (X := X) (1/4096)).names
  refine ⟨⟨hz,hz⟩,⟨hw,hw⟩,?_⟩
  change PairNames (fun _ : X ↦ (L 0,R 0))
  rw [h.left_zero,h.right_zero]
  exact ⟨Names.one.neg,Names.one⟩

include h in
theorem evaluate {y : X → ℝ} (hy : Names y) (hb : ∀ x, |y x| ≤ (1:ℝ)/4096) :
    PairNames (fun x ↦ (L (y x),R (y x))) := by
  have k : Names (fun _ : X ↦ (4096:ℝ)) := by
    simpa using (Rational.QVal.const (X := X) 4096).names
  have time : ∀ x, 4096 * y x ∈ Ioo (-2:ℝ) 2 := by
    intro x
    obtain ⟨hl,hu⟩ := abs_le.mp (hb x)
    constructor <;> linarith
  have he := Rational.computable_reference f hr (h.probe_numerical (X := X))
    (k.multiply hy) time (α := fun _ ↦ probe.sample L R) (fun _ ↦ h.sampled probe)
  have eq (x : X) : probe.sample L R (4096*y x) = (L (y x),R (y x)) := by
    have e : (0:ℝ) + (1/4096)*(4096*y x) = y x := by ring
    simp only [SmallBeams.sample,probe,e]
  simp only [eq] at he
  exact he

theorem initial_names {I : X → SmallBeams} (ha : PairNames (fun x ↦ (I x).a)) :
    PairNames (fun x ↦ (h.window (I x)).x₀) :=
  ⟨(h.evaluate ha.1 (fun x ↦ (pair_fst _).trans (I x).ha)).1,
    (h.evaluate ha.2 (fun x ↦ (pair_snd _).trans (I x).ha)).2⟩

theorem numerical {I : X → SmallBeams} (ha : PairNames (fun x ↦ (I x).a))
    (hb : PairNames (fun x ↦ (I x).b)) :
    Window.Numerical (fun x ↦ h.window (I x)) :=
  ⟨ha,hb,h.initial_names (I := I) ha⟩

end Billiards.Optics.Frame.Reference

namespace Billiards.Entropy.BeamChain
open Billiards.Optics Billiards.Effective Billiards.Coding Billiards.Restart

variable {X : Type} [Primcodable X] {A Q : Type} {blank : A} {T : Table Q A}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {δ : ℝ} {f : Frame E} {r : ℚ} {O : Oval E}
  {hr : |(r:ℝ)| ≤ (1:ℝ)/1024} {L R : ℝ → ℝ}

/-- Only the two beam heights and the two head labels need numerical
algorithms. The side identities are exact geometric hypotheses. -/
theorem clock_from_offsets (S : BeamChain T δ blank f)
    (H : Installed S.sides O) (route : S.Routing) (c : X → Config Q A)
    (h : Computable (fun x ↦ idx (c x).head))
    (h' : Computable (fun x ↦ idx (T.step (c x)).head))
    (er : S.sides.radius = (r:ℝ)) (ref : f.Reference hr L R)
    (I : X → SmallBeams) (ha : PairNames (fun x ↦ (I x).a))
    (hl : ∀ x, S.sides.L ((S.beams.src (address (c x))).point 0) =
      f.coord (L (I x).a.1) (I x).a.1)
    (hu : ∀ x, S.sides.R ((S.beams.dst (address (c x))).point 0) =
      f.coord (R (I x).a.2) (I x).a.2) :
    Names (fun x ↦ (S.returnFamily H H.height_bound route).time (address (c x))) :=
  S.clock_from_endpoints H route c h h' er (ref.initial_names (I := I) ha) ha
    (fun x ↦ Rational.at_origin (ref.window (I x))) hl hu

end Billiards.Entropy.BeamChain
