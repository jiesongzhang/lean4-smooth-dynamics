import PesinBridge.ExampleCat
import PesinBridge.ExampleUpper
import PesinBridge.ExampleRecurrence

/-!
# Sharp oscillation on every expanding line of the cat map

The parameter t measures twice the local arclength in the max metric
on the torus. The bounds hold for every center, without excluding a null set.
-/
open Filter Topology Real Set

namespace InvariantGraphs.ExampleCat

noncomputable section
variable {c : ℝ}

def height (c : ℝ) := ScalarExample.graph T ψ c
def exponent (c : ℝ) := log c / log lam

theorem continuous_height (hc : 1 < c) : Continuous (height c) :=
  ScalarExample.continuous_graph hc bound continuous_T continuous_ψ

theorem invariant_height (hc : 1 < c) (x : X) :
    height c (T x) = c * height c x + ψ x :=
  ScalarExample.invariant hc bound x

theorem exponent_mem (hc : 1 < c) (ha : c < lam) : exponent c ∈ Ioo 0 1 :=
  ⟨div_pos (log_pos hc) (log_pos one_lt_lam),
    (div_lt_one (log_pos one_lt_lam)).mpr (log_lt_log (zero_lt_one.trans hc) ha)⟩

theorem local_distance {t : ℝ} (ht : |t| ≤ 1) (x : X) : dist (E t x) x = |t| / 2 := by
  have he : |lam - 2| ≤ 1 := by
    have hu : √5 ≤ 3 := by nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    rw [abs_le]
    unfold lam
    constructor <;> linarith [sqrt_nonneg 5]
  have hm : |(lam - 2) * t| ≤ |t| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) he
  have h (u : ℝ) (h : |u| ≤ 1) : ‖((u/2 : ℝ) : UnitAddCircle)‖ = |u|/2 := by
    have he' : |u/2| ≤ |(1:ℝ)|/2 := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),abs_one]; linarith
    rw [(AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr he',abs_div,
      abs_of_pos (by norm_num : (0:ℝ)<2)]
  rw [Prod.dist_eq,dist_eq_norm,dist_eq_norm]
  simp only [E, add_sub_cancel_left, h _ ht, h _ (hm.trans ht)]
  exact max_eq_left (by linarith)

theorem uniform_witness (hc : 1 < c) (ha : c < lam) :
    ∃ K > (0:ℝ), ∀ x : X, ∀ r : ℝ, 0 < r → r ≤ 1 → ∃ t,
      |t| < r ∧ K * r ^ exponent c ≤ |height c (E t x) - height c x| := by
  obtain ⟨δ,h⟩ := ScalarExample.graph_witness hc ha T_E T_zero wave (E_zero 0) π
  exact scalar_lower hc ha T_E (invariant_height hc) lip continuous_E (continuous_height hc)
    pi_pos.le (δ := δ) ⟨0,h⟩ E_add dense_orbit

/-- Include the base displacement in the oscillation. -/
def lineOsc (c : ℝ) (x : X) (r : ℝ) : ℝ :=
  ⨆ t : {t : ℝ // |t| < r}, max (dist (E t x) x) |height c (E t x) - height c x|

theorem lineOsc_bounds (hc : 1 < c) (ha : c < lam) :
    ∃ K C : ℝ, 0 < K ∧ 0 < C ∧ ∀ x : X, ∀ r : ℝ, 0 < r → r ≤ 1 →
      K * r ^ exponent c ≤ lineOsc c x r ∧ lineOsc c x r ≤ C * r ^ exponent c := by
  obtain ⟨K,hK,hlo⟩ := uniform_witness hc ha
  obtain ⟨C,hC,hhi⟩ := ScalarExample.graph_holder hc ha T_E bound lip pi_pos.le
  have hp := (exponent_mem hc ha).1
  have h1 := (exponent_mem hc ha).2
  refine ⟨K,max 1 C,hK,lt_max_of_lt_right hC,fun x r hr hr' => ?_⟩
  let d := fun t : {t : ℝ // |t| < r} =>
    max (dist (E t x) x) |height c (E t x) - height c x|
  have hd (t : {t : ℝ // |t| < r}) : d t ≤ max 1 C * r ^ exponent c := by
    have h := t.property.le
    refine max_le ?_ ((hhi t x).trans (mul_le_mul (le_max_right _ _)
      (rpow_le_rpow (abs_nonneg _) h hp.le) (by positivity) (by positivity)))
    rw [local_distance (h.trans hr')]
    have hle : r ≤ r ^ exponent c := by
      simpa using Real.rpow_le_rpow_of_exponent_ge hr hr' h1.le
    exact (show |t.val|/2 ≤ r by linarith).trans (hle.trans
      (le_mul_of_one_le_left (by positivity) (le_max_left _ _)))
  obtain ⟨t,ht,h⟩ := hlo x r hr hr'
  let v : {t : ℝ // |t| < r} := ⟨t,ht⟩
  let : Nonempty {t : ℝ // |t| < r} := ⟨v⟩
  have hbd : BddAbove (range d) := ⟨_,forall_mem_range.mpr hd⟩
  exact ⟨h.trans ((le_max_right _ _).trans (le_ciSup hbd v)),ciSup_le hd⟩

theorem log_limit_of_power_sandwich {w : ℝ → ℝ} {K C p : ℝ} (hK : 0 < K) (hC : 0 < C)
    (h : ∀ r : ℝ, 0 < r → r ≤ 1 → K * r ^ p ≤ w r ∧ w r ≤ C * r ^ p) :
    Tendsto (fun r => log (w r) / log r) (𝓝[>] 0) (𝓝 p) := by
  have ht (b : ℝ) (hb : 0 < b) :
      Tendsto (fun r => log (b * r ^ p) / log r) (𝓝[>] 0) (𝓝 p) := by
    have hl := (tendsto_const_nhds (x := log b)).div_atBot Real.tendsto_log_nhdsGT_zero
    have ht := hl.add (tendsto_const_nhds (x := p))
    rw [zero_add] at ht
    refine ht.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
    rw [log_mul hb.ne' (rpow_pos_of_pos hr.1 _).ne',log_rpow hr.1,add_div,
      mul_div_cancel_right₀ _ (log_neg hr.1 hr.2).ne]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (ht C hC) (ht K hK) ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
    obtain ⟨hl,hu⟩ := h r hr.1 hr.2.le
    exact div_le_div_of_nonpos_of_le (log_neg hr.1 hr.2).le
      (log_le_log ((mul_pos hK (rpow_pos_of_pos hr.1 _)).trans_le hl) hu)
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
    exact div_le_div_of_nonpos_of_le (log_neg hr.1 hr.2).le
      (log_le_log (mul_pos hK (rpow_pos_of_pos hr.1 _)) (h r hr.1 hr.2.le).1)

theorem lineOsc_limit (hc : 1 < c) (ha : c < lam) (x : X) :
    Tendsto (fun r => log (lineOsc c x r) / log r) (𝓝[>] 0) (𝓝 (exponent c)) := by
  obtain ⟨K,C,hK,hC,h⟩ := lineOsc_bounds hc ha
  exact log_limit_of_power_sandwich hK hC (h x)

end
end InvariantGraphs.ExampleCat
