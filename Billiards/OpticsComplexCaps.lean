module

public import Billiards.OpticsComplexAgree
public import Billiards.OpticsComplexParam
public import Billiards.OpticsBeam

@[expose] public section

/-!
# Four complex row types for all chain lengths

The only varying data are the two chords from the side points to
their neighboring cap centers. At the base configuration these are
(1,1) and (-1,-1). The two middle rows are diameters of opposite signs.
All four obtain their holomorphic neighborhoods from real row estimates.
-/

noncomputable section

open Filter Topology
open scoped InnerProductSpace

namespace Billiards.Optics.CRow

/-- The real Euclidean plane, represented by one complex coordinate. -/
def plane : Frame ℂ where
  H := 1
  V := Complex.I
  h_unit := norm_one
  v_unit := Complex.norm_I
  orth := by simp [Complex.inner]

theorem plane_spans : Planar plane := by
  intro x
  rw [← Complex.normSq_eq_norm_sq]
  simp [plane, Complex.inner, Complex.normSq_apply, sq]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem proj_H (f : Frame E) : proj f f.H = (1,0) := by
  simp [proj, f.orth, f.h_unit]

theorem proj_V (f : Frame E) : proj f f.V = (0,1) := by
  have h : ⟪f.V,f.H⟫_ℝ = 0 := by rw [real_inner_comm, f.orth]
  simp [proj, h, f.v_unit]

def diagonalChord : Point := (1,1)
def diameter : Point := (0,2)
def initial : Inputs := (diagonalChord,-diagonalChord)

theorem proj_top (f : Frame E) : proj f f.vertical.diam = diameter := by
  change proj f ((2:ℝ) • f.V) = _
  rw [proj_scale,proj_V]
  simp [diameter]

theorem proj_bottom (f : Frame E) : proj f f.vertical.opp.diam = -diameter := by
  change proj f ((2:ℝ) • -f.V) = _
  rw [smul_neg,proj_neg]
  exact congrArg Neg.neg (proj_top f)

inductive Kind
  | start | finish | up | down

def slot (p : Inputs) : Kind → Slot
  | .start => ⟨(p.1,diameter),false,true⟩
  | .finish => ⟨(-diameter,p.2),true,false⟩
  | .up => ⟨(diameter,diameter),true,true⟩
  | .down => ⟨(-diameter,-diameter),true,true⟩

theorem slot_chart (k : Kind) : ∃ δ L, Chart (slot initial k).base δ L := by
  let p := plane.ports (-plane.H) plane.H (by simp) (by simp)
  cases k with
  | start =>
    have h : (slot initial .start).base = projectRow plane p.A.start.row := by
      change (diagonalChord,diameter) =
        (proj plane (plane.V - -plane.H), proj plane plane.vertical.diam)
      rw [proj_sub,proj_neg,proj_H,proj_V,proj_top]
      simp [diagonalChord]
    rw [h]
    exact plane_spans.chart _
  | finish =>
    have h : (slot initial .finish).base = projectRow plane p.B.finish.row := by
      change (-diameter,-diagonalChord) =
        (proj plane plane.vertical.opp.diam,proj plane (-plane.V - plane.H))
      rw [proj_sub,proj_neg,proj_H,proj_V,proj_bottom]
      simp [diagonalChord]
    rw [h]
    exact plane_spans.chart _
  | up =>
    change ∃ δ L, Chart (diameter,diameter) δ L
    rw [← proj_top plane]
    exact plane_spans.chart plane.vertical.core.row
  | down =>
    change ∃ δ L, Chart (-diameter,-diameter) δ L
    rw [← proj_bottom plane]
    exact plane_spans.chart plane.vertical.opp.core.row

theorem slot_dist (p q : Inputs) (k : Kind) :
    ‖(slot p k).base - (slot q k).base‖ ≤ ‖p-q‖ := by
  cases k
  · change ‖(p.1-q.1,diameter-diameter)‖ ≤ _
    rw [Prod.norm_def, sub_self]
    change max ‖p.1-q.1‖ ‖(0:Point)‖ ≤ ‖p-q‖
    rw [norm_zero,max_eq_left (norm_nonneg _)]
    rw [Prod.norm_def (p-q)]
    exact le_max_left _ _
  · change ‖(-diameter- -diameter,p.2-q.2)‖ ≤ _
    rw [Prod.norm_def, sub_self]
    change max ‖(0:Point)‖ ‖p.2-q.2‖ ≤ ‖p-q‖
    rw [norm_zero,max_eq_right (norm_nonneg _)]
    rw [Prod.norm_def (p-q)]
    exact le_max_right _ _
  · simp [slot]
  · simp [slot]

def Radius (δ : ℝ) : Prop :=
  ∀ (ρ : ℂ), ‖ρ‖ ≤ δ → ∀ p : Inputs, ‖p-initial‖ < δ →
    ∀ k, Regular ρ (slot p k).base

theorem radius_exists : ∃ δ > 0, Radius δ := by
  have h (k : Kind) : ∃ ε > 0, ∀ ρ : ℂ, ‖ρ‖ ≤ ε →
      ∀ p : Inputs, ‖p-initial‖ < ε → Regular ρ (slot p k).base := by
    obtain ⟨_,_,H⟩ := slot_chart k
    obtain ⟨ε,hε,he⟩ := H.tube
    exact ⟨ε,hε,fun ρ hr p hp =>
      he ρ hr _ ((slot_dist p initial k).trans_lt hp)⟩
  choose ε hε he using h
  let δ := min (min (ε .start) (ε .finish)) (min (ε .up) (ε .down))
  have hl (k : Kind) : δ ≤ ε k := by
    cases k
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ, lt_min (lt_min (hε _) (hε _)) (lt_min (hε _) (hε _)), ?_⟩
  exact fun ρ hr p hp k => he k ρ (hr.trans (hl k)) p (hp.trans_le (hl k))

abbrev Layout := ℤ → Kind

def plan (s : Layout) (p : Inputs) : Plan := fun i => slot p (s i)

def region (δ : ℝ) : Set (ℂ × Inputs) :=
  {z | ‖z.1‖ < δ ∧ ‖z.2-initial‖ < δ}

theorem region_open (δ : ℝ) : IsOpen (region δ) :=
  (isOpen_lt continuous_fst.norm continuous_const).inter
    (isOpen_lt (continuous_snd.sub continuous_const).norm continuous_const)

theorem Radius.family {δ : ℝ} (H : Radius δ) (s : Layout) :
    Family (region δ) Prod.fst (fun z => plan s z.2) := by
  refine ⟨fun z hz i => H _ hz.1.le _ hz.2 (s i), fun _ _ => differentiableAt_fst,
    ?_, ?_, ?_⟩
  · intro i z _
    cases hi : s i <;> simp only [plan, hi, slot] <;> fun_prop
  · intro z i
    cases hi : s i <;> simp [plan,hi,slot]
  · intro z i
    cases hi : s i <;> simp [plan,hi,slot]

def normal (s : Layout) (i : ℤ) (z : ℂ × Inputs) :=
  normals (plan s z.2) z.1 i

theorem Radius.hol {δ : ℝ} (H : Radius δ) (s : Layout) (i : ℤ)
    {z : ℂ × Inputs} (hz : z ∈ region δ) : DifferentiableAt ℂ (normal s i) z :=
  (H.family s).normals_hol ((region_open δ).mem_nhds hz) i

theorem Radius.solve {δ : ℝ} (H : Radius δ) (s : Layout)
    {z : ℂ × Inputs} (hz : z ∈ region δ) :
    Solves (plan s z.2) z.1 (fun i => normal s i z) :=
  normals_solve ((H.family s).valid z hz)

end Billiards.Optics.CRow
