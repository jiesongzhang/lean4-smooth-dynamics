module

public import Billiards.OpticsComplexRow

@[expose] public section

/-!
# Uniform contraction for complex cap updates

Only the two base chords are chosen near a nominal row. The displaced
neighbors can range over the whole closed ball of radius two. The same
choice of small radius works for all sites of a fixed row type.
-/

noncomputable section

namespace Billiards.Optics.CRow

abbrev Inputs := Point × Point

def gaps (x y z : Point) : Inputs := (x-y,x-z)

def args (ρ : ℂ) (p : Inputs) (x y z : Point) := p + ρ • gaps x y z

def step (ρ : ℂ) (p : Inputs) (x y z : Point) := angles (args ρ p x y z)

theorem gaps_bound {x y z : Point} (hx : ‖x‖ ≤ 2) (hy : ‖y‖ ≤ 2) (hz : ‖z‖ ≤ 2) :
    ‖gaps x y z‖ ≤ 4 := by
  rw [gaps, Prod.norm_def]
  exact max_le (show ‖x-y‖ ≤ 4 by linarith [norm_sub_le x y])
    (show ‖x-z‖ ≤ 4 by linarith [norm_sub_le x z])

theorem step_size {x y z : Point} {ρ : ℂ} {p c : Inputs} {δ : ℝ}
    (hr : 4*‖ρ‖ ≤ δ/2) (h : ‖p-c‖ < δ/2)
    (hx : ‖x‖ ≤ 2) (hy : ‖y‖ ≤ 2) (hz : ‖z‖ ≤ 2) :
    ‖args ρ p x y z - c‖ < δ := by
  have he : args ρ p x y z - c = p - c + ρ • gaps x y z := by unfold args; abel
  rw [he]
  have hsum := norm_add_le (p-c) (ρ • gaps x y z)
  rw [norm_smul] at hsum
  linarith [mul_le_mul_of_nonneg_left (gaps_bound hx hy hz) (norm_nonneg ρ)]

theorem step_diff {x y z u v w : Point} {r : ℝ} (ρ : ℂ) (p : Inputs)
    (hx : ‖x-u‖ ≤ r) (hy : ‖y-v‖ ≤ r) (hz : ‖z-w‖ ≤ r) :
    ‖args ρ p x y z - args ρ p u v w‖ ≤ ‖ρ‖*(2*r) := by
  rw [args, args, add_sub_add_left_eq_sub, ← smul_sub, norm_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  change ‖((x-y)-(u-v),(x-z)-(u-w))‖ ≤ _
  rw [show x-y-(u-v)=x-u-(y-v) by abel, show x-z-(u-w)=x-u-(z-w) by abel,
    Prod.norm_def]
  exact max_le (show ‖x-u-(y-v)‖ ≤ 2*r by linarith [norm_sub_le (x-u) (y-v)])
    (show ‖x-u-(z-w)‖ ≤ 2*r by linarith [norm_sub_le (x-u) (z-w)])

/-- A base pair at a sufficiently small complex cap radius. -/
def Regular (ρ : ℂ) (p : Inputs) : Prop :=
  ∃ c δ L, Chart c δ L ∧ 4*‖ρ‖ ≤ δ/2 ∧ 2*L*‖ρ‖ ≤ (1:ℝ)/2 ∧ ‖p-c‖ < δ/2

theorem Chart.tube {c : Inputs} {δ L : ℝ} (h : Chart c δ L) :
    ∃ ε > 0, ∀ ρ : ℂ, ‖ρ‖ ≤ ε → ∀ p, ‖p-c‖ < ε → Regular ρ p := by
  have hd := h.radius
  have hl := h.lip_pos
  refine ⟨min (δ/8) (1/(4*L)), by positivity, ?_⟩
  intro ρ hr p hp
  obtain ⟨ha,hb⟩ := le_min_iff.mp hr
  rw [le_div_iff₀ (by positivity : 0 < 4*L)] at hb
  exact ⟨c,δ,L,h,by linarith,by linarith,by linarith [(lt_min_iff.mp hp).1]⟩

variable {ρ : ℂ} {p : Inputs} {x y z u v w : Point}

theorem Regular.bound (h : Regular ρ p) (hx : ‖x‖ ≤ 2) (hy : ‖y‖ ≤ 2) (hz : ‖z‖ ≤ 2) :
    ‖step ρ p x y z‖ ≤ 2 := by
  obtain ⟨_,_,_,hc,hr,_,hp⟩ := h
  exact hc.bound _ (step_size hr hp hx hy hz)

theorem Regular.contract (h : Regular ρ p)
    (hx : ‖x‖ ≤ 2) (hy : ‖y‖ ≤ 2) (hz : ‖z‖ ≤ 2)
    (hu : ‖u‖ ≤ 2) (hv : ‖v‖ ≤ 2) (hw : ‖w‖ ≤ 2)
    {r : ℝ} (ha : ‖x-u‖ ≤ r) (hb : ‖y-v‖ ≤ r) (hd : ‖z-w‖ ≤ r) :
    ‖step ρ p x y z - step ρ p u v w‖ ≤ r/2 := by
  obtain ⟨c,δ,L,hc,hr,hk,hp⟩ := h
  have hs := hc.lip _ _ (step_size hr hp hx hy hz) (step_size hr hp hu hv hw)
  have he := mul_le_mul_of_nonneg_left (step_diff ρ p ha hb hd) hc.lip_pos.le
  unfold step
  linarith [mul_le_mul_of_nonneg_right hk ((norm_nonneg _).trans ha)]

theorem Regular.hol (h : Regular ρ p) (hx : ‖x‖ ≤ 2) (hy : ‖y‖ ≤ 2) (hz : ‖z‖ ≤ 2) :
    DifferentiableAt ℂ angles (args ρ p x y z) := by
  obtain ⟨_,_,_,hc,hr,_,hp⟩ := h
  exact hc.hol _ (step_size hr hp hx hy hz)

theorem step_hol {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    {a : U} {r : U → ℂ} {D : U → Inputs} {X Y Z : U → Point}
    (h : Regular (r a) (D a))
    (hr : DifferentiableAt ℂ r a) (hD : DifferentiableAt ℂ D a)
    (hX : DifferentiableAt ℂ X a) (hY : DifferentiableAt ℂ Y a)
    (hZ : DifferentiableAt ℂ Z a)
    (hx : ‖X a‖ ≤ 2) (hy : ‖Y a‖ ≤ 2) (hz : ‖Z a‖ ≤ 2) :
    DifferentiableAt ℂ (fun t => step (r t) (D t) (X t) (Y t) (Z t)) a := by
  have hg : DifferentiableAt ℂ (fun t => args (r t) (D t) (X t) (Y t) (Z t)) a :=
    hD.add (hr.smul ((hX.sub hY).prodMk (hX.sub hZ)))
  exact (h.hol hx hy hz).comp a hg

end Billiards.Optics.CRow
