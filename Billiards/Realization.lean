module

public import Billiards.Embedding
public import Billiards.Parameters
public import Billiards.Dyadic
public import Billiards.Simulation
public import Billiards.RestartLocal
public import Billiards.RestartEscape

/-!
# The symbolic part of Theorem B

The embedding is selected once for an alphabet and a state set, before
the reversible rule is supplied. The geometric input is explicitly
quantified in the conclusion.
-/

@[expose] public section
noncomputable section
namespace Billiards.Coding
open Restart Filter Topology
open scoped Topology

variable {A Q : Type} {blank : A} {δ : ℝ} (P : Parameters A Q blank δ)

namespace Parameters

theorem finite_height {c : Config Q A} (hc : c.finiteTape blank) :
    ∃ d : Binary, d.val = height P.alphabet P.label P.scale c := by
  obtain ⟨L,h⟩ := hc
  have eq : (Binary.mk 1 P.a).val = P.scale := by simp [Binary.val,scale]
  refine ⟨inputCode P.alphabet P.label ⟨1,P.a⟩ P.b L c, ?_⟩
  rw [inputCode_correct P.alphabet P.label _ P.radix blank P.zero _ _ h,eq]

theorem beam_fits (c : Config Q A) (n : ℕ) :
    (beam P.alphabet P.label P.scale P.pos c n).enlarged ⊆ Set.Ioo (-δ) δ := by
  intro y hy
  have hc := P.alphabet.cylinder_inside c.tape n
  have hs := slot_inside (idx c.head)
  let I := P.slotFor c.state
  let K := box P.label P.scale P.pos c.state c.head
  apply P.state_fits c.state
  exact ⟨((I.lower_sub _ hs).trans (K.lower_sub _ hc)).trans hy.1,
    hy.2.trans ((K.upper_sub _ hc).trans (I.upper_sub _ hs))⟩

def beams (T : Table Q A) := matching P.alphabet P.label P.scale P.pos blank T

theorem beams_fit (T : Table Q A) (i : Address Q A) :
    ((P.beams T).src i).enlarged ⊆ Set.Ioo (-δ) δ ∧
    ((P.beams T).dst i).enlarged ⊆ Set.Ioo (-δ) δ :=
  ⟨P.beam_fits (reprAt blank i) (idx i.1+1),
    P.beam_fits (T.step (reprAt blank i)) (idx i.1+1)⟩

end Parameters

variable [TopologicalSpace A] [DiscreteTopology A] [TopologicalSpace Q] [DiscreteTopology Q]

theorem address_near (p : Coordinates Q A) :
    ∀ᶠ q in 𝓝 p, address (config q) = address (config p) := by
  have hp : ∀ᶠ q in 𝓝 p, q.1 = p.1 :=
    continuous_fst.continuousAt.preimage_mem_nhds (isOpen_discrete _ |>.mem_nhds
      (Set.mem_singleton p.1))
  have hw : ∀ᶠ q in 𝓝 p, ∀ i : Fin (idx p.1.2 + 1), q.2 (cell i.val) = p.2 (cell i.val) := by
    rw [Filter.eventually_all]
    intro i
    have h : Continuous (fun q : Coordinates Q A ↦ q.2 (cell i.val)) :=
      (continuous_apply _).comp continuous_snd
    exact h.continuousAt.preimage_mem_nhds (isOpen_discrete _ |>.mem_nhds
      (Set.mem_singleton (p.2 (cell i.val))))
  filter_upwards [hp,hw] with q h e
  symm
  apply Agree.address_eq
  exact ⟨congrArg Prod.fst h.symm,congrArg Prod.snd h.symm,
    fun i hi ↦ (e ⟨i,hi⟩).symm⟩

theorem time_locally_constant (τ : Address Q A → ℝ) (p : Coordinates Q A) :
    ∀ᶠ q in 𝓝 p, τ (address (config q)) = τ (address (config p)) :=
  (address_near p).mono fun _ h ↦ congrArg τ h

/-- Uniform choice of alphabet and labels. Every injective raw rule yields
a countable matching. Any realization of this matching has the exact
first-return relation, including avoidance of the full position section. -/
theorem symbolic_realization [Finite A] [Finite Q] (blank : A) (hδ : 0 < δ) :
    ∃ P : Parameters A Q blank δ,
    IsEmbedding (coordHeight P.alphabet P.label P.scale) ∧
    (∀ c : Config Q A, c.finiteTape blank →
      ∃ d : Binary, d.val = height P.alphabet P.label P.scale c) ∧
    ∀ U : RawTable Q A, Function.Injective U.step →
      ∃ T : Table Q A, T.step = U.step ∧
      ∀ φ : Motion, ∀ R : BeamReturn (P.beams T) (Set.Ioo (-δ) δ) φ,
      ∀ c : Config Q A,
        φ (R.time (address c)) (encode P.alphabet P.label P.scale c) =
          encode P.alphabet P.label P.scale (U.step c) ∧
        ∀ t : ℝ, 0 < t → t < R.time (address c) →
          φ t (encode P.alphabet P.label P.scale c) ∉ crossingSet (Set.Ioo (-δ) δ) := by
  obtain ⟨P⟩ := chooseParameters (Q := Q) blank hδ
  refine ⟨P,isEmbedding_height _ _ _ P.pos,fun _ ↦ P.finite_height,?_⟩
  intro U hU
  obtain ⟨T,_,_,he⟩ := U.normalize blank hU
  refine ⟨T,he,?_⟩
  intro φ R c
  rw [← he]
  exact R.first_return c

end Billiards.Coding
