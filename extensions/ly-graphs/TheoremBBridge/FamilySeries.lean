import TheoremBBridge.FamilyTorus
import TheoremBBridge.FamilyDense
import PesinBridge.ExampleSeparation

/-!
# Fast translations for the Fourier family

The affine displacement along an expanding line is the sum of forcing
differences at negative times, weighted by powers of the vertical multiplier.
The geometric majorant is uniform on every bounded parameter strip.
-/

open Set Filter Topology Real
open scoped LedrappierYoung.CatModel
open InvariantGraphs InvariantGraphs.ExampleCat

namespace LedrappierYoung.Fourier
noncomputable section

variable (d : Data) {c : ℝ}

theorem past_orbit (n : ℕ) (t : ℝ) (x : X) :
    (base d.A).symm^[n] (orbit d.v t x) =
      orbit d.v (d.l⁻¹ ^ n * t) ((base d.A).symm^[n] x) :=
  inverse_iterate_action (T := (base d.A).toEquiv) (zero_lt_one.trans d.expanding)
    (base_orbit d) n t x

def translationTerm (c : ℝ) (x : X) (t : ℝ) (n : ℕ) : ℝ :=
  c^n * (forcing d.k ((base d.A).symm^[n+1] (orbit d.v t x)) -
    forcing d.k ((base d.A).symm^[n+1] x))

/-- The term numbered zero uses the first preimages of both endpoints. -/
def translation (c : ℝ) (x : X) (t : ℝ) := ∑' n, translationTerm d c x t n

theorem translation_majorant (hc : 1 < c) (x : X) (t : ℝ) (n : ℕ) :
    ‖translationTerm d c x t n‖ ≤ (π * |t| / d.l) * (c / d.l)^n := by
  have hp := zero_lt_one.trans d.expanding
  have hcn := pow_pos (zero_lt_one.trans hc) n
  rw [translationTerm,past_orbit,Real.norm_eq_abs,abs_mul,abs_of_pos hcn]
  refine (mul_le_mul_of_nonneg_left (forcing_lip d _ _) hcn.le).trans_eq ?_
  rw [abs_mul,abs_of_pos (pow_pos (inv_pos.mpr hp) (n+1)),pow_succ,div_pow,inv_pow]
  ring

theorem translation_summable (hc : 1 < c) (hl : c < d.l) (x : X) (t : ℝ) :
    Summable (fun n => ‖translationTerm d c x t n‖) := by
  have hp := zero_lt_one.trans d.expanding
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (translation_majorant d hc x t)
    ((summable_geometric_of_lt_one (div_pos (zero_lt_one.trans hc) hp).le
      ((div_lt_one hp).mpr hl)).mul_left (π * |t| / d.l))

theorem translation_hasSum (hc : 1 < c) (hl : c < d.l) (x : X) (t : ℝ) :
    HasSum (fun n : ℕ => c^n * (forcing d.k ((base d.A).symm^[n+1] (orbit d.v t x)) -
      forcing d.k ((base d.A).symm^[n+1] x))) (translation d c x t) :=
  (translation_summable d hc hl x t).of_norm.hasSum

theorem translation_bound (hc : 1 < c) (hl : c < d.l) (x : X) (t : ℝ) :
    |translation d c x t| ≤ π / (d.l - c) * |t| := by
  have hp := zero_lt_one.trans d.expanding
  have hq := (div_pos (zero_lt_one.trans hc) hp).le
  have hr := (div_lt_one hp).mpr hl
  have hg := (summable_geometric_of_lt_one hq hr).mul_left (π * |t| / d.l)
  have hs := translation_summable d hc hl x t
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hs).trans
    ((hs.tsum_le_tsum (translation_majorant d hc x t) hg).trans_eq ?_)
  rw [tsum_mul_left,tsum_geometric_of_lt_one hq hr,one_sub_div hp.ne']
  field_simp

theorem translation_uniform (hc : 1 < c) (hl : c < d.l) (R : ℝ) :
    TendstoUniformlyOn
      (fun N (p : X × ℝ) => ∑ n ∈ Finset.range N, translationTerm d c p.1 p.2 n)
      (fun p => translation d c p.1 p.2) atTop {p | |p.2| ≤ R} := by
  have hp := zero_lt_one.trans d.expanding
  have hq := (div_pos (zero_lt_one.trans hc) hp).le
  have hr := (div_lt_one hp).mpr hl
  refine tendstoUniformlyOn_tsum_nat (f := fun n (p : X × ℝ) => translationTerm d c p.1 p.2 n)
    ((summable_geometric_of_lt_one hq hr).mul_left (π * R / d.l)) ?_
  intro n p hp'
  refine (translation_majorant d hc p.1 p.2 n).trans ?_
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hp' pi_pos.le) hp.le) (pow_nonneg hq n)

theorem joint_orbit (v : Vec) : Continuous (fun p : X × ℝ => orbit v p.2 p.1) := by
  have h : Continuous (fun t : ℝ => (t : UnitAddCircle)) := AddCircle.continuous_mk' 1
  exact ((continuous_fst.comp continuous_fst).add
    (h.comp (continuous_const.mul continuous_snd))).prodMk
    ((continuous_snd.comp continuous_fst).add (h.comp (continuous_const.mul continuous_snd)))

theorem joint_translation (hc : 1 < c) (hl : c < d.l) :
    Continuous (fun p : X × ℝ => translation d c p.1 p.2) := by
  have hterm (n : ℕ) : Continuous (fun p : X × ℝ => translationTerm d c p.1 p.2 n) := by
    have h := (smooth_forcing d.k).continuous.comp ((base d.A).symm.continuous.iterate (n+1))
    exact continuous_const.mul ((h.comp (joint_orbit d.v)).sub (h.comp continuous_fst))
  rw [continuous_iff_continuousAt]
  intro p
  let R := |p.2| + 1
  have hs : {q : X × ℝ | |q.2| ≤ R} ∈ 𝓝 p :=
    (continuous_snd.abs.tendsto p) (ge_mem_nhds (lt_add_of_pos_right _ one_pos))
  have hu := (translation_uniform d hc hl R).continuousOn (Eventually.frequently
    (.of_forall fun N => (continuous_finsetSum _ (fun n _ => hterm n)).continuousOn))
  exact (hu p (mem_of_mem_nhds hs)).continuousAt hs

/-- Composing translations along the same expanding orbit adds their displacements. -/
theorem translation_add (hc : 1 < c) (hl : c < d.l) (x : X) (s t : ℝ) :
    translation d c x (s+t) =
      translation d c (orbit d.v t x) s + translation d c x t := by
  refine (translation_hasSum d hc hl x _).unique ?_
  refine ((translation_hasSum d hc hl (orbit d.v t x) s).add
    (translation_hasSum d hc hl x t)).congr_fun (fun n => ?_)
  simp only [orbit_add]
  ring

/-- Removing the first term leaves the translation for the preimages,
multiplied by the vertical expansion. -/
theorem translation_step (hc : 1 < c) (hl : c < d.l) (x : X) (t : ℝ) :
    translation d c x t =
      forcing d.k (orbit d.v (d.l⁻¹*t) ((base d.A).symm x)) -
      forcing d.k ((base d.A).symm x) +
      c * translation d c ((base d.A).symm x) (d.l⁻¹*t) := by
  have hi : (base d.A).symm (orbit d.v t x) =
      orbit d.v (d.l⁻¹*t) ((base d.A).symm x) := by
    simpa only [Function.iterate_one,pow_one] using past_orbit d 1 t x
  rw [translation,(translation_summable d hc hl x t).of_norm.tsum_eq_zero_add,
    translation,← tsum_mul_left]
  congr 1
  · simp only [translationTerm,pow_zero,one_mul,Nat.zero_add,Function.iterate_one,hi]
  · refine tsum_congr fun n => ?_
    unfold translationTerm
    rw [Function.iterate_succ_apply _ (n+1),Function.iterate_succ_apply _ (n+1),
      hi,pow_succ',mul_assoc]

end
end LedrappierYoung.Fourier
