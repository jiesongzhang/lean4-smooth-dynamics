import TheoremBBridge.ExampleOffset
import TheoremBBridge.ExampleFiber

/-!
# Explicit fast lifts over the entire expanding line

The lift is constructed in the forcing axis. The injectivity assertion
quantifies over all projective points, including the line at infinity.
-/

open Set Filter Topology Real
open InvariantGraphs InvariantGraphs.ExampleCat InvariantGraphs.ExampleProjective
open InvariantGraphs.ExampleVertical

namespace LedrappierYoung.CatModel
noncomputable section

variable {a b c τ : ℝ}

theorem offset_decay (hc : 1 < c) (hl : c < lam) (i : Bool) (x : X) (u : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      dist (sectionMap i c (T.symm^[n] x))
        (offset i c (T.symm^[n] (E u x)) (c⁻¹ ^ n * defect c x (E u x))) ≤
          C * exp (-log lam * n) := by
  obtain ⟨B,hB,h⟩ := offset_comparison i hc (defect c x (E u x))
  have hB' := zero_le_one.trans hB
  let D := π * |u| / lam / (1 - c / lam)
  have ht : Tendsto (fun n : ℕ => |u| * exp (-log lam * n)) atTop (𝓝 0) := by
    have hm := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (log_pos one_lt_lam)
    simpa [neg_mul] using (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hm)).const_mul |u|
  refine ⟨max (|u|/2) (B * D),le_max_of_le_left (by positivity),?_⟩
  filter_upwards [ht.eventually (ge_mem_nhds one_pos)] with n hn
  rw [Prod.dist_eq]
  apply max_le
  · change dist (T.symm^[n] x) (T.symm^[n] (E u x)) ≤ _
    rw [line_distance x u n hn]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le
  · refine ((h _ _ n).trans (mul_le_mul_of_nonneg_left (defect_error hc hl x u n) hB')).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le

/-- The partner is defined on the base fast line by the scalar discrepancy. -/
def partner (i : Bool) (c : ℝ) (x y : X) := offset i c y (defect c x y)

theorem partner_mem (ha : 1 < a) (hab : a < b) (hb : b < lam) (i : Bool)
    (hτ : 0 ≤ τ) (hl : τ < log lam) (x : X) {y : X} (hy : y ∈ FastLeaf T τ x) :
    let c := if i then b else a
    partner i c x y ∈ FastLeaf (system ha (ha.trans hab) i).toEquiv τ (sectionMap i c x) := by
  let c := if i then b else a
  have hc : 1 < c := by cases i; exact ha; exact ha.trans hab
  have hc' : c < lam := by cases i; exact hab.trans hb; exact hb
  obtain ⟨u,rfl⟩ := fast_subset_line hτ hy
  obtain ⟨C,hC,hd⟩ := offset_decay hc hc' i x u
  refine ⟨log lam,hl,C,hC,?_⟩
  filter_upwards [hd] with n hn
  let F := system ha (ha.trans hab) i
  change dist (F.symm^[n] (sectionMap i c x))
    (F.symm^[n] (offset i c (E u x) (defect c x (E u x)))) ≤ _
  rw [backward_graph (graph_properties ha hab hb i),past_offset]
  exact hn

/-- Above both fiber multipliers every fast base partner has a unique lift. -/
theorem bijective_projection (ha : 1 < a) (hab : a < b) (hb : b < lam) (i : Bool)
    (hτ : log b ≤ τ) (hl : τ < log lam) (x : X) :
    let c := if i then b else a
    BijOn Prod.fst (FastLeaf (system ha (ha.trans hab) i).toEquiv τ (sectionMap i c x))
      (FastLeaf T τ x) := by
  refine ⟨fun _ hz => project_fast (graph_properties ha hab hb i) hz,
    unique_projection ha hab hb i hτ x,?_⟩
  intro y hy
  exact ⟨_,partner_mem ha hab hb i ((log_pos (ha.trans hab)).le.trans hτ) hl x hy,rfl⟩

end
end LedrappierYoung.CatModel
