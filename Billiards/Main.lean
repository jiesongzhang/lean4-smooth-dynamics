module

public import Billiards.Joined
public import Billiards.RuleData
public import Billiards.Serialization
public import Billiards.EntropyUniversal

/-!
# The geometric theorems, with their quantifiers

Neither existence statement assumes optical data, an encoding, a
universal machine or a billiard flow. The declarations name the exact
computability assertions they contain. In particular no uniform
boundary evaluator is asserted here.
-/

@[expose] public section
noncomputable section
namespace Billiards
open Coding Restart Entropy UniversalReduction
open Restart.Compiler (Program)

/-- One numerical encoder for every reversible local instruction table
with the specified blank symbol, alphabet and states. See RuleData for
the quantitative estimates, including the suspension statement. -/
theorem rules_and_entropy (A Q : Type) [Finite A] [Finite Q] [Nonempty Q]
    [TopologicalSpace A] [DiscreteTopology A] [TopologicalSpace Q] [DiscreteTopology Q]
    (blank : A) :
    ∃ (a : ℕ) (P : Parameters A Q blank ((2:ℝ)^a)⁻¹) (e : Coding.Record → ℕ × ℕ),
      Topology.IsEmbedding (coordHeight P.alphabet P.label P.scale) ∧
      (∀ c : Config Q A, height P.alphabet P.label P.scale c ∈
        Set.Ioo (-((2:ℝ)^a)⁻¹) ((2:ℝ)^a)⁻¹) ∧
      Computable e ∧ (∀ c : Config Q A, ∀ L : ℕ,
        (∀ k : ℤ, L < k.natAbs → c.tape k = blank) →
        value (e (recordOf P c L)) = height P.alphabet P.label P.scale c) ∧
      ∀ U : RawTable Q A, Function.Injective U.step →
        ∃ (T : Table Q A) (D : PhysicalTable P T), T.step = U.step ∧ RuleData D := by
  obtain ⟨a,h⟩ := geometric_tables
  obtain ⟨P⟩ := chooseParameters (Q := Q) blank (show (0:ℝ) < ((2:ℝ)^a)⁻¹ by positivity)
  obtain ⟨e,he,hf⟩ := exact_encoder P
  refine ⟨a,P,e,isEmbedding_height _ _ _ P.pos,P.fits_height,he,hf,?_⟩
  intro U hu
  obtain ⟨T,_,_,ht⟩ := U.normalize blank hu
  obtain ⟨D⟩ := h P T
  exact ⟨T,D,ht,D.rule_data ⟨fun _ ↦ blank,Classical.arbitrary Q,0⟩⟩

/-- The same table and heights test halting by entry into a rectangle
and by periodicity. Nonhalting is equivalent to having the entire
vertical orbit in the omega-limit set. -/
theorem universality_and_vertical :
    ∃ (a : ℕ) (U : Input) (P : Parameters U.machine.A U.machine.Q U.machine.blank ((2:ℝ)^a)⁻¹)
      (D : PhysicalTable P U.machine.table),
      UniversalBilliard D.O ((2:ℝ)^a)⁻¹ (detector U P) (fun x ↦ reduction U P x.2 x.1) ∧
      Function.Injective (fun x : Program × ℕ ↦ value (reduction U P x.2 x.1)) ∧
      CollisionData D.O (closure D.chain.visited) ∧
      (∀ p n, ¬ (Nat.Partrec.Code.eval p n).Dom ↔
        VerticalLimit D.O standardFrame D.chain.sides.radius (reduction U P n p)) ∧
      (∀ n (F : (ℕ × ℕ) → Prop), (∀ p : Program, F (reduction U P n p) ↔
        VerticalLimit D.O standardFrame D.chain.sides.radius (reduction U P n p)) →
        ¬ REPred F) := by
  obtain ⟨a,U,P,D,_,_,_,_,hc,hi,hb⟩ := one_table
  refine ⟨a,U,P,D,hb,hi,hc,?_,?_⟩
  · intro p n
    have he := vertical_on_input U D.chain D.installed D.routing p n
    rwa [D.data] at he
  · intro n F hagree
    apply vertical_not_re U D.chain D.installed D.routing n F
    intro p
    rw [D.data]
    exact hagree p

end Billiards
