module

public import Billiards.OpticsComplexLayout

@[expose] public section

/-!
# The complex endpoint slope

Each side uses the forward chord after choosing its orientation.
The only additional denominator is 1 plus the horizontal component
of that chord's direction. It is nonzero near the base chord (1,1).
-/

noncomputable section

open Metric Filter Topology

namespace Billiards.Optics.CRow

def response (x : Point) : ℂ := -(direction x).2 / (1 + (direction x).1)

theorem response_C1 : ContDiffAt ℂ 1 response diagonalChord := by
  have hs : square diagonalChord = (((Real.sqrt 2)^2:ℝ):ℂ) := by
    rw [Real.sq_sqrt (by norm_num)]
    norm_num [square,diagonalChord]
  have hc : ContDiffAt ℂ 1 direction diagonalChord := by
    apply direction_C1
    rw [hs]
    exact Or.inl (by rw [Complex.ofReal_re]; positivity)
  have hn : 1 + (direction diagonalChord).1 ≠ 0 := by
    rw [direction, hs, inverse_factor (by positivity)]
    have h : 1 + (Real.sqrt 2)⁻¹ ≠ 0 := by positivity
    change (1:ℂ) + (((Real.sqrt 2)⁻¹:ℝ):ℂ) * 1 ≠ 0
    rw [mul_one]
    exact_mod_cast h
  exact hc.snd.neg.div (contDiffAt_const.add hc.fst) hn

/-- A common scale for both the complex cap chart and endpoint slope. -/
structure Scope (ε L : ℝ) : Prop where
  radius : Radius ε
  pos : 0 < ε
  small : ε ≤ 1
  lip_pos : 0 < L
  hol : ∀ x, ‖x-diagonalChord‖ < 3*ε → DifferentiableAt ℂ response x
  bound : ∀ x, ‖x-diagonalChord‖ < 3*ε → ‖response x‖ ≤ L
  lip : ∀ x y, ‖x-diagonalChord‖ < 3*ε → ‖y-diagonalChord‖ < 3*ε →
    ‖response x - response y‖ ≤ L * ‖x-y‖

theorem scope_exists : ∃ ε L, Scope ε L := by
  obtain ⟨δ,hδ,H⟩ := radius_exists
  let p := diagonalChord
  have hc : ContDiffAt ℂ 1 response p := response_C1
  obtain ⟨d,U,hU,hcont,hder⟩ := contDiffAt_one_iff.mp hc
  have hs : HasStrictFDerivAt response (d p) p :=
    hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
      (eventually_of_mem hU hder) (hcont.continuousAt hU)
  obtain ⟨K,W,hW,hLip⟩ := hs.exists_lipschitzOnWith
  have hlt : ‖response p‖ < ‖response p‖ + 1 := by linarith
  have hb : {q | ‖response q‖ < ‖response p‖ + 1} ∈ 𝓝 p :=
    hc.continuousAt.norm (gt_mem_nhds hlt)
  obtain ⟨r,hr,hd⟩ := Metric.mem_nhds_iff.mp (inter_mem hU (inter_mem hW hb))
  let ε := min (min δ 1) (r/3)
  have hε : 0 < ε := by unfold ε; positivity
  have hδ' : ε ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have h₁ : ε ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hεr : ε ≤ r/3 := min_le_right _ _
  have hin {q : Point} (hq : ‖q-p‖ < 3*ε) :
      q ∈ U ∩ (W ∩ {q | ‖response q‖ < ‖response p‖ + 1}) :=
    hd (by rw [mem_ball, dist_eq_norm]; linarith)
  refine ⟨ε,(K:ℝ) + ‖response p‖ + 1, ?_,hε,h₁,by positivity,?_,?_,?_⟩
  · exact fun ρ hρ q hq => H _ (hρ.trans hδ') q (hq.trans_le hδ')
  · exact fun q hq => (hder q (hin hq).1).differentiableAt
  · intro q hq
    have hh : ‖response q‖ < ‖response p‖ + 1 := (hin hq).2.2
    linarith [K.coe_nonneg]
  · intro q v hq hv
    have hm := hLip.dist_le_mul q (hin hq).2.1 v (hin hv).2.1
    rw [dist_eq_norm, dist_eq_norm] at hm
    exact hm.trans (mul_le_mul_of_nonneg_right
      (by linarith [norm_nonneg (response p)]) (norm_nonneg _))

def incoming (s : Layout) (i : ℤ) (z : ℂ × Inputs) := z.2.1 + z.1 • normal s i z
def outgoing (s : Layout) (i : ℤ) (z : ℂ × Inputs) := -(z.2.2 + z.1 • normal s i z)

variable {ε L : ℝ} (H : Scope ε L) {z : ℂ × Inputs}

theorem norm_components (x : Inputs) : ‖x.1‖ ≤ ‖x‖ ∧ ‖x.2‖ ≤ ‖x‖ := by
  rw [Prod.norm_def]
  exact ⟨le_max_left _ _, le_max_right _ _⟩

include H

theorem Scope.inside_in (s : Layout) (i : ℤ) (hz : z ∈ region ε) :
    ‖incoming s i z - diagonalChord‖ < 3*ε := by
  have ha : ‖z.2.1 - diagonalChord‖ < ε :=
    (norm_components (z.2-initial)).1.trans_lt hz.2
  have hb := mul_le_mul_of_nonneg_left ((H.radius.solve s hz).bound i) (norm_nonneg z.1)
  have he : incoming s i z - diagonalChord =
      (z.2.1-diagonalChord) + z.1 • normal s i z := by unfold incoming; abel
  rw [he]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_smul]
  linarith [hz.1]

theorem Scope.inside_out (s : Layout) (i : ℤ) (hz : z ∈ region ε) :
    ‖outgoing s i z - diagonalChord‖ < 3*ε := by
  have ha : ‖z.2.2 - -diagonalChord‖ < ε :=
    (norm_components (z.2-initial)).2.trans_lt hz.2
  have hb := mul_le_mul_of_nonneg_left ((H.radius.solve s hz).bound i) (norm_nonneg z.1)
  have he : outgoing s i z - diagonalChord =
      -((z.2.2 - -diagonalChord) + z.1 • normal s i z) := by unfold outgoing; abel
  rw [he,norm_neg]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_smul]
  linarith [hz.1]

theorem Scope.in_hol (s : Layout) (i : ℤ) (hz : z ∈ region ε) :
    DifferentiableAt ℂ (fun w => response (incoming s i w)) z := by
  have hc : DifferentiableAt ℂ (incoming s i) z :=
    differentiableAt_snd.fst.add (differentiableAt_fst.smul (H.radius.hol s i hz))
  exact (H.hol _ (H.inside_in s i hz)).comp z hc

theorem Scope.out_hol (s : Layout) (i : ℤ) (hz : z ∈ region ε) :
    DifferentiableAt ℂ (fun w => response (outgoing s i w)) z := by
  have hc : DifferentiableAt ℂ (outgoing s i) z :=
    (differentiableAt_snd.snd.add (differentiableAt_fst.smul (H.radius.hol s i hz))).neg
  exact (H.hol _ (H.inside_out s i hz)).comp z hc

end Billiards.Optics.CRow
