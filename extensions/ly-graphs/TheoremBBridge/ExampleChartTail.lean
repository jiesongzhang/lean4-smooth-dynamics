import TheoremBBridge.ExampleBaseLeaf
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Fast partners enter a common compact affine patch in negative time

This step applies to the entire projective bundle. Membership in the
chosen chart is deduced from the tail estimate and compactness.
-/

open Set Filter Topology Real
open InvariantGraphs InvariantGraphs.ExampleCat InvariantGraphs.ExampleProjective
open InvariantGraphs.ExampleVertical

namespace LedrappierYoung.CatModel
noncomputable section

variable {τ : ℝ}

theorem fast_small {Z : Type} [MetricSpace Z] {f : Z ≃ Z} {x y : Z}
    (hτ : 0 ≤ τ) (hy : y ∈ FastLeaf f τ x) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, dist (f.symm^[n] y) (f.symm^[n] x) ≤ δ := by
  obtain ⟨s,hs,C,_,he⟩ := hy
  have hp := hτ.trans_lt hs
  have ht : Tendsto (fun n : ℕ => C * exp (-s*n)) atTop (𝓝 0) := by
    have hm := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hp
    simpa [neg_mul] using (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hm)).const_mul C
  filter_upwards [he, ht.eventually (ge_mem_nhds hd)] with n hn hn'
  rw [dist_comm]
  exact hn.trans hn'

variable {a b c : ℝ} {F : X × Plane ≃ₜ X × Plane} {g : X → X × Plane}

theorem backward_base (h : GraphProperties F g a b c) (n : ℕ) (z : X × Plane) :
    (F.symm^[n] z).1 = T.symm^[n] z.1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    apply T.injective
    rw [← h.projection, F.apply_symm_apply, T.apply_symm_apply]

theorem project_fast (h : GraphProperties F g a b c) {x : X} {z : X × Plane}
    (hz : z ∈ FastLeaf F.toEquiv τ (g x)) : z.1 ∈ FastLeaf T τ x := by
  obtain ⟨s,hs,C,hC,hz⟩ := hz
  refine ⟨s,hs,C,hC,?_⟩
  filter_upwards [hz] with n hn
  change dist (F.symm^[n] (g x)) (F.symm^[n] z) ≤ _ at hn
  rw [Prod.dist_eq, backward_base h, backward_base h, h.right_inverse] at hn
  exact le_of_max_le_left hn

theorem chart_tail (h : GraphProperties F g a b c) (hτ : 0 ≤ τ) :
    ∃ K : Set V, IsCompact K ∧ ∀ x : X, ∀ z ∈ FastLeaf F.toEquiv τ (g x),
      ∀ᶠ n : ℕ in atTop, (F.symm^[n] z).2 ∈ embed '' K := by
  obtain ⟨S,hS,hs⟩ := h.compact_chart
  obtain ⟨δ,hδ,hδ'⟩ := (hS.image continuous_embed).exists_cthickening_subset_open
    openEmbedding_embed.isOpen_range (image_subset_range _ _)
  let R := Metric.cthickening δ (embed '' S)
  have hc : IsCompact R := Metric.isClosed_cthickening.isCompact
  refine ⟨coords '' R, hc.image_of_continuousOn (continuousOn_coords.mono hδ'), ?_⟩
  intro x z hz
  filter_upwards [fast_small hτ hz hδ] with n hn
  change dist (F.symm^[n] z) (F.symm^[n] (g x)) ≤ δ at hn
  rw [backward_graph h,Prod.dist_eq] at hn
  have hr : (F.symm^[n] z).2 ∈ R := Metric.mem_cthickening_of_dist_le _ _ _ _
    (hs _) (le_of_max_le_right hn)
  refine ⟨_,mem_image_of_mem coords hr,?_⟩
  obtain ⟨v,hv⟩ := hδ' hr
  rw [← hv, coords_embed]

end
end LedrappierYoung.CatModel
