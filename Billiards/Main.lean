module

public import Billiards.Joined
public import Billiards.RuleData
public import Billiards.Serialization
public import Billiards.EntropyOneTable
public import Billiards.RestartAnalyticApplication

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


/-- Three tests of one finite input at the same dyadic launch point. -/
def FiniteTests (O : Oval Plane) (δ ρ : ℝ) (W : Set Point) : Prop :=
  ∃ d : Interpreter.Description → ℕ × ℕ,
    Computable d ∧ Function.Injective (fun x ↦ value (d x)) ∧
    ∀ x, value (d x) ∈ Set.Ioo (-δ) δ ∧ ValidFlight O (value (d x)) ∧
      (Interpreter.Reaches x ↔ Reaches (physical O) W (d x)) ∧
      (Interpreter.Reaches x ↔ Periodic (physical O) (d x)) ∧
      (¬ Interpreter.Reaches x ↔ VerticalLimit O standardFrame ρ (d x))

theorem finite_tests {O : Oval Plane} {δ ρ : ℝ} {W : Set Point}
    {e : Program × ℕ → ℕ × ℕ}
    (hi : Function.Injective (fun x ↦ value (e x)))
    (hb : UniversalBilliard O δ W e) (hd : DiameterCriterion O ρ e) :
    FiniteTests O δ ρ W := by
  obtain ⟨_,_,_,_,_,_,hc,hv,hf,hh,_⟩ := hb
  obtain ⟨f,hr,hfi,he⟩ := Interpreter.compile_tables
  let g (x : Interpreter.Description) := (f x,(0:ℕ))
  have hg : Primrec g := Primrec.pair hr (Primrec.const _)
  have hin : Function.Injective g := fun _ _ h ↦ hfi (congrArg Prod.fst h)
  exact ⟨e ∘ g,hc.comp hg.to_comp,hi.comp hin,fun x ↦ ⟨hv (g x),hf (g x),
    (he x 0).symm.trans (hh (f x) 0).1,(he x 0).symm.trans (hh (f x) 0).2,
    (not_congr (he x 0).symm).trans (hd.2.2.1 (f x) 0)⟩⟩

/-- One fixed oval for finite instruction tables and finite tapes.
The set K here is the closure of the physical impacts. -/
theorem finite_input_dynamics :
    ∃ (a : ℕ) (U : Input) (P : Parameters U.machine.A U.machine.Q U.machine.blank ((2:ℝ)^a)⁻¹)
      (D : PhysicalTable P U.machine.table),
      let δ := ((2:ℝ)^a)⁻¹
      let W := detector U P
      let K := closure (D.chain.hits D.O)
      let e := fun x : Program × ℕ ↦ reduction U P x.2 x.1
      UniversalBilliard D.O δ W e ∧
      FiniteTests D.O δ D.chain.sides.radius W ∧
      CollisionData D.O K ∧ SuspensionData D.O K := by
  obtain ⟨a,U,P,D,hi,hb,hd,hc,hs⟩ := same_table_dynamics
  exact ⟨a,U,P,D,hb,finite_tests hi hb hd,hc,hs⟩

/-- A single nonempty beam in the physical construction already
excludes an analytic boundary under the local defining-function
convention. -/
theorem PhysicalTable.not_analytic {A Q : Type} {blank : A} {δ : ℝ}
    {P : Parameters A Q blank δ} {T : Table Q A} (D : PhysicalTable P T)
    (c : Config Q A) : ¬ AnalyticObstruction.AnalyticBoundary D.O :=
  (D.chain.returnFamily D.installed D.installed.height_bound D.routing).not_analytic
    standardFrame_full (address c)

end Billiards
