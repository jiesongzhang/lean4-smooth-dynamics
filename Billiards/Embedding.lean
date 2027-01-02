module

public import Billiards.Cylinders

/-!
# Topological embedding

Writing the configuration space in product coordinates equips it with
the product topology on two-sided tapes and discrete label coordinates.
The head is unbounded. Inverting each compact tape slice suffices because
the enlarged boxes isolate the slices in the image.
-/

@[expose] public section
noncomputable section
open Filter Topology
open scoped Topology

namespace Billiards.Coding
open Restart

abbrev Coordinates (Q A : Type) := (Q × ℤ) × (ℤ → A)

variable {A Q : Type} (D : Alphabet A) (label : Q ↪ ℕ) (ρ : ℝ)

def config (p : Coordinates Q A) : Config Q A := ⟨p.2,p.1.1,p.1.2⟩

def coordHeight (p : Coordinates Q A) : ℝ := height D label ρ (config p)

theorem recover_labels (hρ : 0 < ρ) (p q : Coordinates Q A)
    (h : coordHeight D label ρ q ∈ (box label ρ hρ p.1.1 p.1.2).enlarged) :
    q.1 = p.1 := by
  by_contra hn
  have he : p.1.1 ≠ q.1.1 ∨ p.1.2 ≠ q.1.2 := by
    by_contra! hh
    exact hn (Prod.ext hh.1 hh.2).symm
  exact Set.disjoint_left.mp (box_sep label ρ hρ he).disjoint h
    (Beam.mem_enlarged _ (height_mem D label ρ hρ (config q)))

variable [TopologicalSpace A] [DiscreteTopology A] [TopologicalSpace Q] [DiscreteTopology Q]

theorem continuous_coordHeight : Continuous (coordHeight D label ρ) := by
  let v (qk : Q × ℤ) := 4 * ((label qk.1 : ℝ) + 1) * ρ
  let w (qk : Q × ℤ) := (slot (idx qk.2)).width
  have hv : Continuous v := continuous_of_discreteTopology
  have hw : Continuous w := continuous_of_discreteTopology
  exact (hv.comp continuous_fst).add (continuous_const.mul
    ((hw.comp continuous_fst).add
      ((hw.comp continuous_fst).mul (D.continuous_tape.comp continuous_snd))))

theorem slice_embedding [Finite A] (hρ : 0 < ρ) (r : Q × ℤ) :
    IsEmbedding (fun t ↦ coordHeight D label ρ (r,t)) := by
  have hc := (continuous_coordHeight D label ρ).comp
    (continuous_const (y := r) |>.prodMk (continuous_id (X := ℤ → A)))
  apply (hc.isClosedEmbedding ?_).isEmbedding
  intro t u h
  have e := height_injective D label ρ hρ (a₁ := config (r,t)) (a₂ := config (r,u)) h
  exact congrArg Config.tape e

theorem isEmbedding_height [Finite A] (hρ : 0 < ρ) :
    IsEmbedding (coordHeight D label ρ) := by
  let H := coordHeight D label ρ
  refine ⟨isInducing_iff_nhds.mpr ?_,?_⟩
  · intro p
    let F := comap H (𝓝 (H p))
    apply le_antisymm
    · exact (continuous_coordHeight D label ρ).continuousAt.le_comap
    · have hH : Tendsto H F (𝓝 (H p)) := tendsto_comap
      let I := box label ρ hρ p.1.1 p.1.2
      have hm : H p ∈ Set.Ioo I.lower I.upper := by
        have hh : I.left ≤ H p ∧ H p ≤ I.left + I.width :=
          height_mem D label ρ hρ (config p)
        unfold Beam.lower Beam.upper
        constructor <;> linarith [I.pos]
      have hl : ∀ᶠ q in F, q.1 = p.1 := by
        filter_upwards [hH.eventually (isOpen_Ioo.mem_nhds hm)] with q hq
        exact recover_labels D label ρ hρ p q (Set.Ioo_subset_Icc_self hq)
      have ht : Tendsto Prod.snd F (𝓝 p.2) := by
        apply (slice_embedding D label ρ hρ p.1).tendsto_nhds_iff.mpr
        apply hH.congr'
        filter_upwards [hl] with q hq
        change H q = H (p.1,q.2)
        rw [← hq]
      have hp : Tendsto Prod.fst F (𝓝 p.1) :=
        tendsto_const_nhds.congr' (hl.mono fun _ he ↦ he.symm)
      exact hp.prodMk_nhds ht
  · rintro ⟨⟨q,k⟩,t⟩ ⟨⟨r,l⟩,u⟩ h
    have he : (Config.mk t q k) = (Config.mk u r l) := height_injective D label ρ hρ h
    simp only [Config.mk.injEq] at he
    rw [he.1,he.2.1,he.2.2]

end Billiards.Coding
