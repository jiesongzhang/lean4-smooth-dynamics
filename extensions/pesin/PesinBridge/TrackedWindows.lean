import PesinBridge.GapPartner
import PesinBridge.FastBoxShrink

/-!
# Finite covers by neighborhoods sharing orbit coordinates

A strict margin at an anchor and compactness of the parameter window
control all parameters at nearby centers simultaneously. The cover is
finite for each prescribed depth. Its cardinality may grow with depth.
-/

open Filter Topology Set MeasureTheory Bundle Manifold
open scoped ContDiff Manifold
open SmoothDynamics.Pesin RenormalisationCLT.Pesin.Maldonado
open RenormalisationCLT.PesinUnstable.Charts

namespace InvariantGraphs.FastBox

local notation "I(" d ")" => 𝓘(ℝ, Eu d)

variable {k du : ℕ} {M : Type} [MetricSpace M] [ChartedSpace (Eu k) M]
  [MeasurableSpace M] {μ : Measure M} {f : M ≃ M} {τ : ℝ}
  (b : FastBox μ f τ k du) {α a l K δ t : ℝ}

/-- At fixed depth a single chart and a single sequence work on each
member of the cover, even for pairs from different plaques in that member. -/
def FiniteTracking (α a l K δ t : ℝ) (n : ℕ) : Prop :=
  ∃ (F : Finset b.A) (U : b.A → Set M), b.A ⊆ ⋃ x ∈ F, U x ∧
    ∀ x ∈ F, IsOpen (U x) ∧ x.val ∈ U x ∧
      ∃ (S : GapSequence du (k-du) a l K δ)
        (Φ : OpenPartialHomeomorph (Coord du (k-du)) M),
        S.β = α / 2 ∧ Φ 0 = x.val ∧
        (∃ (c z : M) (J : Coord du (k-du) ≃L[ℝ] Eu k), Φ = affineChart I(k) c z J) ∧
        (∀ y ∈ b.A ∩ U x, ∀ u ∈ b.B, b.q (y, u) ∈ Φ.target ∧
          ∀ i ≤ n, ‖S.past (Φ.symm (b.q (y, u))) i‖ < 1 / 2 * Real.exp (-t * i)) ∧
        ∀ y ∈ b.A ∩ U x, ∀ z ∈ b.A ∩ U x, ∀ u ∈ b.B, ∀ w ∈ b.B,
          S.Tracks t 1 n (Φ.symm (b.q (y, u))) (Φ.symm (b.q (z, w)))

/-- Each parameter has a quarter of the total allowance at the anchor.
Enlarge this to a half for all parameters in a common neighborhood. -/
theorem finiteTracking_of_slack
    (h : ∀ x ∈ b.A, ∃ (S : GapSequence du (k-du) a l K δ)
      (Φ : OpenPartialHomeomorph (Coord du (k-du)) M),
      S.β = α / 2 ∧ Φ 0 = x ∧
      (∃ (c z : M) (J : Coord du (k-du) ≃L[ℝ] Eu k), Φ = affineChart I(k) c z J) ∧
      ∀ u ∈ b.B, b.q (x, u) ∈ Φ.target ∧ ∀ i : ℕ,
        ‖S.past (Φ.symm (b.q (x, u))) i‖ ≤ 1 / 4 * Real.exp (-t * i))
    (n : ℕ) : b.FiniteTracking α a l K δ t n := by
  classical
  choose S Φ hβ hzero haff hq using fun x : b.A => h x.val x.property
  let V (x : b.A) := (Φ x).target ∩ (Φ x).symm ⁻¹'
    (⋂ i ∈ Iic n, {p | ‖(S x).past p i‖ < 1 / 2 * Real.exp (-t * i)})
  have ho (x : b.A) : IsOpen (V x) :=
    (Φ x).isOpen_inter_preimage_symm ((finite_Iic n).isOpen_biInter fun i _ =>
      isOpen_lt ((S x).continuous_past i).norm continuous_const)
  have hull (x : b.A) : ∃ U : Set M, IsOpen U ∧ x.val ∈ U ∧
      ∀ y ∈ b.A ∩ U, ∀ u ∈ b.B, b.q (y, u) ∈ V x := by
    obtain ⟨O, hO, he⟩ := _root_.continuousOn_iff'.mp b.cont _ (ho x)
    have hsub : {x.val} ×ˢ b.B ⊆ O := by
      rintro ⟨z, u⟩ ⟨hz, hu⟩
      change z = x.val at hz
      subst z
      obtain ⟨ht, hbound⟩ := hq x u hu
      have hmem : b.q (x.val, u) ∈ V x := by
        refine ⟨ht, mem_iInter₂.mpr fun i _ => (hbound i).trans_lt ?_⟩
        exact mul_lt_mul_of_pos_right (show (1:ℝ) / 4 < 1 / 2 by norm_num) (Real.exp_pos _)
      have hpair : (x.val, u) ∈ b.q ⁻¹' V x ∩ (b.A ×ˢ b.B) :=
        ⟨hmem, x.property, hu⟩
      rw [he] at hpair
      exact hpair.1
    obtain ⟨U, W, hU, _, hx, hw, hh⟩ :=
      generalized_tube_lemma isCompact_singleton b.compactB hO hsub
    refine ⟨U, hU, hx (mem_singleton _), fun y hy u hu => ?_⟩
    have hpair : (y, u) ∈ O ∩ (b.A ×ˢ b.B) := ⟨hh ⟨hy.2, hw hu⟩, hy.1, hu⟩
    rw [← he] at hpair
    exact hpair.1
  choose U hU hx hmem using hull
  obtain ⟨F, hF⟩ := b.compactA.elim_finite_subcover U hU
    (fun x hxA => mem_iUnion.mpr ⟨⟨x, hxA⟩, hx _⟩)
  refine ⟨F, U, hF, fun x _ => ⟨hU x, hx x, S x, Φ x, hβ x, hzero x, haff x, ?_, ?_⟩⟩
  · intro y hy u hu
    obtain ⟨ht, hbound⟩ := hmem x y hy u hu
    exact ⟨ht, fun i hi => mem_iInter₂.mp hbound i hi⟩
  · intro y hy z hz u hu w hw i hi
    have hp (y : M) (hy : y ∈ b.A ∩ U x) (u) (hu : u ∈ b.B) :
        ‖(S x).past ((Φ x).symm (b.q (y, u))) i‖ < 1 / 2 * Real.exp (-t * i) :=
      mem_iInter₂.mp (hmem x y hy u hu).2 i hi
    refine (norm_sub_le _ _).trans ((add_lt_add (hp y hy u hu) (hp z hz w hw)).le.trans_eq ?_)
    ring

end InvariantGraphs.FastBox
