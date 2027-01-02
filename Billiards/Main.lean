module

public import Billiards.Joined
public import Billiards.RuleData
public import Billiards.Serialization
public import Billiards.EntropyOneTable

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


set_option maxHeartbeats 1800000 in
/-- One fixed oval for finite instruction tables and finite tapes.
The set K here is the closure of the physical impacts. The same
input supplies all three dynamical tests. -/
theorem finite_input_dynamics :
    ∃ (a : ℕ) (U : Input) (P : Parameters U.machine.A U.machine.Q U.machine.blank ((2:ℝ)^a)⁻¹)
      (D : PhysicalTable P U.machine.table) (γ : ℝ → Plane)
      (W : Set Point) (d : Interpreter.Description → ℕ × ℕ),
      let δ := ((2:ℝ)^a)⁻¹
      let K := closure (D.chain.hits D.O)
      Polar.Parametrizes D.O γ ∧ (∀ t, 0 < Rounding.curvature γ D.O.normal t) ∧
      (∀ y ∈ Set.Icc (-δ) δ, standardFrame.coord (1/2) y ∈ interior D.O.body) ∧
      IsOpen W ∧ DyadicWindow W ∧ IsCompact (closure W) ∧
      (∀ p ∈ closure W, standardFrame.coord p.1 p.2 ∈ interior D.O.body) ∧
      Computable d ∧ Function.Injective (fun x ↦ value (d x)) ∧
      (∀ x, value (d x) ∈ Set.Ioo (-δ) δ ∧ ValidFlight D.O (value (d x)) ∧
        (Interpreter.Reaches x ↔ Reaches (physical D.O) W (d x)) ∧
        (Interpreter.Reaches x ↔ Periodic (physical D.O) (d x)) ∧
        (¬ Interpreter.Reaches x ↔ VerticalLimit D.O standardFrame D.chain.sides.radius (d x))) ∧
      UndecidableOn δ (Reaches (physical D.O) W) ∧ UndecidableOn δ (Periodic (physical D.O)) ∧
      CollisionData D.O K ∧ SuspensionData D.O K := by
  obtain ⟨a,U,P,D,hi,hb,hd,hc,hs⟩ := same_table_dynamics
  obtain ⟨γ,hγ,hκ⟩ := D.regular.parametrize
  obtain ⟨_,_,ho,hw,hk,hl,hcomp,hv,hf,hh,hu,hp⟩ := hb
  obtain ⟨f,hr,hfi,he⟩ := Interpreter.compile_tables
  let g (x : Interpreter.Description) := (f x,(0:ℕ))
  have hg : Primrec g := Primrec.pair hr (Primrec.const _)
  have hin : Function.Injective g := fun _ _ h ↦ hfi (congrArg Prod.fst h)
  let d (x : Interpreter.Description) := reduction U P 0 (f x)
  refine ⟨a,U,P,D,γ,detector U P,d,hγ,hκ,fun _ hy ↦ D.installed.closed_section hy,
    ho,hw,hk,hl,hcomp.comp hg.to_comp,hi.comp hin,?_,hu,hp,hc,hs⟩
  intro x
  exact ⟨hv (g x),hf (g x),(he x 0).symm.trans (hh (f x) 0).1,
    (he x 0).symm.trans (hh (f x) 0).2,(not_congr (he x 0).symm).trans (hd.2.2.1 (f x) 0)⟩

end Billiards
