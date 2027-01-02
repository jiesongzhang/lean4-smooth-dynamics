module

public import Billiards.OpticsComplexCaps

@[expose] public section

/-!
# Complex end effects on alternating chains

Translation identifies the last rows of every even-length chain with
the final half-chain. All three plans use the same parameter region,
and the reference normals have no dependence on the opposite end.
-/

noncomputable section

namespace Billiards.Optics.CRow

def core (i : ℤ) : Kind := if i%2 = 0 then .up else .down
def flipped (i : ℤ) : Kind := if i%2 = 0 then .down else .up

def left (i : ℤ) : Kind := if i = 0 then .start else core i
def right (i : ℤ) : Kind := if i = 0 then .finish else flipped i
def chain (d : ℕ) (i : ℤ) : Kind :=
  if i = 0 then .start else if i = (d:ℤ) then .finish else core i

theorem core_shift {d : ℕ} (hd : d%2 = 1) (i : ℤ) : core (i+d) = flipped i := by
  by_cases hi : i%2 = 0
  · simp [core, flipped, hi, show (i+(d:ℤ))%2 ≠ 0 by omega]
  · simp [core, flipped, hi, show (i+(d:ℤ))%2 = 0 by omega]

variable {z : ℂ × Inputs} {δ : ℝ}

theorem Radius.first (H : Radius δ) (hz : z ∈ region δ) (d : ℕ) :
    ‖normal (chain d) 0 z - normal left 0 z‖ ≤ err d := by
  apply (H.solve (chain d) hz).localization (H.solve left hz)
    ((H.family _).valid z hz) 0 d
  intro j _ hj
  simp [plan,chain,left,show j ≠ (d:ℤ) by omega]

theorem Radius.last (H : Radius δ) (hz : z ∈ region δ) {d : ℕ} (hd : d%2 = 1) :
    ‖normal (chain d) d z - normal right 0 z‖ ≤ err d := by
  have h := (H.solve (chain d) hz).shift (d:ℤ)
  have hv : Valid (fun i => plan (chain d) z.2 (i+d)) z.1 :=
    fun i => (H.family (chain d)).valid z hz (i+d)
  have ht : ‖normal (chain d) (0+(d:ℤ)) z - normal right 0 z‖ ≤ err d := by
    apply h.localization (H.solve right hz) hv 0 d
    intro j hj _
    simp [plan,chain,right,show j+(d:ℤ) ≠ 0 by omega,core_shift hd]
  simpa using ht

theorem left_independent (ρ : ℂ) (a b c : Point) :
    normal left 0 (ρ,a,b) = normal left 0 (ρ,a,c) := by
  have h : plan left (a,b) = plan left (a,c) := by
    funext i
    by_cases hi : i = 0
    · simp [plan,left,hi,slot]
    · by_cases he : i%2 = 0 <;> simp [plan,left,hi,core,he,slot]
  exact congrArg (fun p => normals p ρ 0) h

theorem right_independent (ρ : ℂ) (a b c : Point) :
    normal right 0 (ρ,a,c) = normal right 0 (ρ,b,c) := by
  have h : plan right (a,c) = plan right (b,c) := by
    funext i
    by_cases hi : i = 0
    · simp [plan,right,hi,slot]
    · by_cases he : i%2 = 0 <;> simp [plan,right,hi,flipped,he,slot]
  exact congrArg (fun p => normals p ρ 0) h

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : Frame E}

def chords (p : Frame.Ports f) : Inputs :=
  (proj f (f.V - p.A.pt), proj f (-f.V - p.B.pt))

def projectSite (f : Frame E) (s : Site E) : Slot :=
  ⟨projectRow f s.row,s.usePrev,s.useNext⟩

theorem proj_start (p : Frame.Ports f) :
    slot (chords p) .start = projectSite f p.A.start := by
  change Slot.mk ((chords p).1,diameter) false true =
    Slot.mk ((chords p).1,proj f f.vertical.diam) false true
  rw [proj_top]

theorem proj_finish (p : Frame.Ports f) :
    slot (chords p) .finish = projectSite f p.B.finish := by
  change Slot.mk (-diameter,(chords p).2) true false =
    Slot.mk (proj f f.vertical.opp.diam,(chords p).2) true false
  rw [proj_bottom]

theorem proj_core (p : Frame.Ports f) (i : ℤ) :
    slot (chords p) (core i) = projectSite f (f.vertical.infinite i) := by
  by_cases he : i%2 = 0
  · simp only [core,Axis.infinite,Axis.alt,he,ite_true]
    change Slot.mk (diameter,diameter) true true =
      Slot.mk (proj f f.vertical.diam,proj f f.vertical.diam) true true
    rw [proj_top]
  · simp only [core,Axis.infinite,Axis.alt,he,ite_false]
    change Slot.mk (-diameter,-diameter) true true =
      Slot.mk (proj f f.vertical.opp.diam,proj f f.vertical.opp.diam) true true
    rw [proj_bottom]

theorem proj_flipped (p : Frame.Ports f) (i : ℤ) :
    slot (chords p) (flipped i) = projectSite f (f.vertical.opp.infinite i) := by
  have h := proj_core p (i+((1:ℕ):ℤ))
  rw [core_shift (d := 1) (by decide), Axis.infinite, f.vertical.alt_shift (d := 1) (by decide)] at h
  exact h

theorem proj_left (p : Frame.Ports f) :
    plan left (chords p) = projectPlan f p.A.leftHalf := by
  funext i
  change slot (chords p) (left i) = projectSite f (p.A.leftHalf i)
  by_cases hi : i = 0
  · simpa [left, Endpoint.leftHalf,hi] using proj_start p
  · simpa [left, Endpoint.leftHalf,hi] using proj_core p i

theorem proj_right (p : Frame.Ports f) :
    plan right (chords p) = projectPlan f p.B.rightHalf := by
  funext i
  change slot (chords p) (right i) = projectSite f (p.B.rightHalf i)
  by_cases hi : i = 0
  · simpa [right, Endpoint.rightHalf,hi] using proj_finish p
  · simpa [right, Endpoint.rightHalf,hi] using proj_flipped p i

theorem proj_chain (p : Frame.Ports f) (d : ℕ) :
    plan (chain d) (chords p) = projectPlan f (p.A.segment p.B d) := by
  funext i
  change slot (chords p) (chain d i) = projectSite f (p.A.segment p.B d i)
  by_cases hi : i = 0
  · simpa [chain, Endpoint.segment,hi] using proj_start p
  · by_cases hj : i = (d:ℤ)
    · rw [chain, Endpoint.segment, ite_eq_right hi, ite_eq_right hi, ite_eq_left hj, ite_eq_left hj]
      exact proj_finish p
    · simpa [chain, Endpoint.segment,hi,hj] using proj_core p i

end Billiards.Optics.CRow
