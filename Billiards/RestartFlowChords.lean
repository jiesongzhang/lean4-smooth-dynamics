module

public import Billiards.RestartFlowMotion
public import Billiards.RestartFlowEnergy

/-!
# Flight between consecutive vertices of a polygon

Every open leg is interior by strict convexity. Thus the given normal
and the incoming and outgoing directions certify a next impact, even
when the leg starts at the interior section.
-/

@[expose] public section

noncomputable section
namespace Billiards.Flow

open Entropy Optics
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def aim (f : Frame E) (y : ℝ) : E × E := (f.coord (1/2) y, -f.H)

def vertex (f : Frame E) (P : ℕ → E) (n i : ℕ) : E × E := (P i, outgoing f P n i)

def project (f : Frame E) (p : E × E) : PhasePoint :=
  ((X f p.1, Y f p.1), (X f p.2, Y f p.2))

def embed (f : Frame E) (p : PhasePoint) : E × E :=
  (f.coord p.1.1 p.1.2, f.coord p.2.1 p.2.2)

/-- Physical motion in the coordinates of the section. -/
def billiard (O : Oval E) (f : Frame E) : Motion :=
  fun t p => project f (motion O t (embed f p))

@[simp] theorem embed_launch (f : Frame E) (y : ℝ) :
    embed f (launch y) = aim f y := by
  simp [embed, launch, aim, Frame.coord]

@[simp] theorem project_embed (f : Frame E) (p : PhasePoint) :
    project f (embed f p) = p := by simp [project, embed]

@[simp] theorem billiard_zero (O : Oval E) (f : Frame E) (p : PhasePoint) :
    billiard O f 0 p = p := by rw [billiard, motion_zero, project_embed]

theorem horizontal (f : Frame E) (a y t : ℝ) :
    advance (f.coord a y, -f.H) t = (f.coord (a-t) y, -f.H) := by
  simp only [advance, Frame.coord, sub_smul, smul_neg]
  congr 1
  abel

variable {O : Oval E} {p q : E} {v : E} {d : ℝ}

theorem inside_chord (hp : p ∈ O.body) (hq : q ∈ O.body) (hne : p ≠ q)
    (endpt : p + d • v = q) (s : ℝ) (hs : 0 < s) (hd : s < d) :
    p + s • v ∈ interior O.body := by
  have dp := hs.trans hd
  have lt := (div_lt_one dp).mpr hd
  refine O.strict.openSegment_subset hp hq hne
    ⟨1-s/d, s/d, sub_pos.mpr lt, div_pos hs dp, by ring, ?_⟩
  rw [← endpt, smul_add, smul_smul, div_mul_cancel₀ _ dp.ne', sub_smul, one_smul]
  abel

variable {f : Frame E} {P : ℕ → E} {n : ℕ} {y z : ℝ}

namespace Polygon

variable (h : Polygon O f n y z P)
include h

theorem entry (hy : f.coord (1/2) y ∈ interior O.body) :
    Impact O (aim f y) (entryTime f P) (vertex f P n 0) := by
  have hb := h.boundary 0 (Nat.zero_le _)
  have he : (advance (aim f y) (entryTime f P)).1 = P 0 := by
    obtain ⟨a, _, ha⟩ := h.left
    rw [aim, horizontal, entryTime, ha, X_coord, sub_sub_cancel]
  refine ⟨lt_of_lt_of_le zero_lt_one h.entry_bound, ?_, he, hb, ?_⟩
  · exact inside_chord (interior_subset hy) (O.boundary_inside hb)
      (fun e => hb.2 (e ▸ hy)) (v := -f.H) he
  · have eq := h.reflects 0 (Nat.zero_le _)
    rw [incoming, ite_eq_left rfl] at eq
    exact eq

omit h in
theorem arrival (i : ℕ) (hi : i < n) :
    (advance (vertex f P n i) (leg P i)).1 = P (i+1) := by
  simp only [advance, vertex, outgoing, ite_eq_right hi.ne, leg, rescale_dir]
  abel

theorem chord (i : ℕ) (hi : i < n) :
    Impact O (vertex f P n i) (leg P i) (vertex f P n (i+1)) := by
  have he := arrival (P := P) (f := f) i hi
  have hb := h.boundary (i+1) hi
  refine ⟨lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (h.leg_bound i hi),
    ?_, he, hb, ?_⟩
  · exact inside_chord (O.boundary_inside (h.boundary i hi.le)) (O.boundary_inside hb)
      (h.distinct i hi).symm (v := outgoing f P n i) he
  · change bounce (outgoing f P n i) (O.normal (P (i+1))) = _
    have hv : outgoing f P n i = incoming f P (i+1) := by
      simp [outgoing, incoming, hi.ne]
    rw [hv]
    exact h.reflects _ hi

theorem last :
    advance (vertex f P n n) (exitTime f P n) = aim f z := by
  obtain ⟨b, _, hb⟩ := h.right
  rw [vertex, outgoing, ite_eq_left rfl, exitTime, hb, X_coord, horizontal, sub_sub_cancel]
  rfl

theorem exit (hz : f.coord (1/2) z ∈ interior O.body) :
    Clear O (vertex f P n n) (exitTime f P n) := by
  have hb := h.boundary n le_rfl
  have he : (advance (vertex f P n n) (exitTime f P n)).1 = f.coord (1/2) z :=
    congrArg Prod.fst h.last
  refine ⟨le_trans (by norm_num) h.exit_bound, fun u hu hv => ?_⟩
  rcases hv.eq_or_lt with eq | lt
  · rw [eq, he]
    exact hz
  · exact inside_chord (O.boundary_inside hb) (interior_subset hz)
      (fun e => hb.2 (e.symm ▸ hz)) (v := outgoing f P n n) he u hu lt

end Polygon
end Billiards.Flow
