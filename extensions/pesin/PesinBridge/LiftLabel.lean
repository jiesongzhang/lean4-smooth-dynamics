import PesinBridge.BorelLift
import PesinBridge.LawCode
import SmoothDynamics.Subordinate
import SmoothDynamics.ConditionalTower

/-!
# An increasing partition for the lifted fast relation

A conditional law codes each lifted leaf within its base atom on a conull
set. Recording the whole past enforces increasingness on the entire space.
For points whose past stays in the conull set this adds no distinctions,
since both the base atom relation and the lifted leaf relation persist
under backward iteration.
-/

open Filter MeasureTheory MeasurableSpace ProbabilityTheory Set
open SmoothDynamics.Subordinate SmoothDynamics.ConditionalPlaques
open SmoothDynamics.ConditionalTower SmoothDynamics.FastLeaves

namespace InvariantGraphs

/-- A measurable label for a backward-invariant relation on a conull
set can be replaced by an increasing label. Include the given coarse
observation at time zero to ensure refinement everywhere. -/
theorem increasing_label_of_backward_relation {M Y C : Type}
    [MeasurableSpace M] [mY : MeasurableSpace Y] [StandardBorelSpace Y]
    [MeasurableSpace C] [StandardBorelSpace C]
    {μ : Measure M} {f : M ≃ M} {a : M → Y} {c : M → C}
    {U : Set M} {R : M → M → Prop}
    (hf : Measurable f.symm) (hpres : MeasurePreserving f μ μ)
    (ha : Measurable a) (hc : Measurable c) (hU : ∀ᵐ x ∂μ, x ∈ U)
    (hcode : ∀ x ∈ U, ∀ y ∈ U, c y = c x ↔ a y = a x ∧ R x y)
    (hinc : mY.comap a ≤ (mY.comap a).comap f)
    (hback : ∀ x y, R x y → R (f.symm x) (f.symm y)) :
    ∃ (B : Type) (mB : MeasurableSpace B) (_ : StandardBorelSpace B)
      (b : M → B) (Z : Set M), Measurable b ∧ mY.comap a ≤ mB.comap b ∧
        mB.comap b ≤ (mB.comap b).comap f ∧ (∀ᵐ x ∂μ, x ∈ Z) ∧
          ∀ x ∈ Z, ∀ y ∈ Z, b y = b x ↔ a y = a x ∧ R x y := by
  let d (x : M) := (a x, c x)
  let Z := {x : M | ∀ n : ℕ, f.symm^[n] x ∈ U}
  have hi : MeasurePreserving f.symm μ μ :=
    MeasurePreserving.symm ⟨f, hpres.measurable, hf⟩ hpres
  have hZ : ∀ᵐ x ∂μ, x ∈ Z :=
    ae_all_iff.mpr fun n => (hi.iterate n).quasiMeasurePreserving.ae hU
  have hstep {x y : M} (h : a y = a x) : a (f.symm y) = a (f.symm x) := by
    rw [comap_comp] at hinc
    have hg : Measurable[mY.comap (a ∘ f)] a := measurable_iff_comap_le.mpr hinc
    exact hg.factorsThrough (by simp only [Function.comp_apply, Equiv.apply_symm_apply, h])
  refine ⟨ℕ → Y × C, inferInstance, inferInstance, past f d, Z,
    measurable_past hf (ha.prodMk hc), ?_, increasing f d, hZ, ?_⟩
  · let : MeasurableSpace M := pastAlg f d
    have h : Measurable (past f d) := comap_measurable _
    exact (h.eval (a := 0)).fst.comap_le
  intro x hx y hy
  constructor
  · intro h
    exact (hcode x (hx 0) y (hy 0)).mp (congrArg Prod.snd (congrFun h 0))
  · intro h
    have hiter (n : ℕ) :
        a (f.symm^[n] y) = a (f.symm^[n] x) ∧ R (f.symm^[n] x) (f.symm^[n] y) := by
      induction n with
      | zero => exact h
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact ⟨hstep ih.1, hback _ _ ih.2⟩
    funext n
    exact Prod.ext (hiter n).1 ((hcode _ (hx n) _ (hy n)).mpr (hiter n))

/-- Refine a subordinate increasing label by the fast leaf of the section.
Both σ-algebra inclusions hold on the entire space.
The description of atoms is simultaneous for all pairs in one conull set. -/
theorem exists_increasing_lift_label {M N : Type} [MetricSpace M] [MetricSpace N]
    [CompactSpace M] [CompactSpace N] [MeasurableSpace M] [BorelSpace M]
    [MeasurableSpace N] [BorelSpace N] {Y : Type} [mY : MeasurableSpace Y]
    [StandardBorelSpace Y] {μ : Measure M} [IsProbabilityMeasure μ]
    {a : M → Y} {f : M ≃ M} {F : N ≃ N} {proj : N → M} {φ : M → N} {t : ℝ}
    (hpr : Continuous proj) (hm : Measurable φ) (hF : Continuous F.symm)
    (hf : Measurable f.symm) (hpres : MeasurePreserving f μ μ)
    (hφ : Function.Semiconj φ f F)
    (hbij : ∀ᵐ x ∂μ, BijOn proj (FastLeaf F t (φ x)) (FastLeaf f t x))
    (ha : Measurable a) (hsub : ∀ᵐ x ∂μ, ∀ y, a y = a x → y ∈ FastLeaf f t x)
    (hinc : mY.comap a ≤ (mY.comap a).comap f) :
    ∃ (B : Type) (mB : MeasurableSpace B) (_ : StandardBorelSpace B)
      (b : M → B) (Z : Set M), Measurable b ∧ mY.comap a ≤ mB.comap b ∧
        mB.comap b ≤ (mB.comap b).comap f ∧ (∀ᵐ x ∂μ, x ∈ Z) ∧
          ∀ x ∈ Z, ∀ y ∈ Z, b y = b x ↔ a y = a x ∧ φ y ∈ FastLeaf F t (φ x) := by
  obtain ⟨V, L, _, hV, hL, hlift⟩ := measurable_fast_lift hpr hm hF hbij
  let κ := (condExpKernel μ (mY.comap a)).comap id (measurable_id'' ha.comap_le)
  let U := {x : M | x ∈ V ∧ (∀ y, a y = a x → y ∈ FastLeaf f t x) ∧
    ∀ᵐ y ∂law μ a x, a y = a x}
  have hU : ∀ᵐ x ∂μ, x ∈ U := hV.and (hsub.and (ae_same_label ha))
  obtain ⟨C, mC, hC, c, hc, hcode⟩ := exists_law_code (Z := U) ha κ
    (fun _ _ _ _ he => law_eq_of_label_eq he) (fun _ hx => hx.2.2)
    hF (fun x hx => (hlift x hx.1).1) (fun _ hx => hx.2.1)
    hL (fun x hx => (hlift x hx.1).2)
  apply increasing_label_of_backward_relation hf hpres ha hc hU hcode hinc
  have hb : Function.Semiconj φ f.symm F.symm := by
    intro z
    apply F.injective
    rw [← hφ, f.apply_symm_apply, F.apply_symm_apply]
  intro x y h
  rwa [hb y, hb x, fastLeaf_eq, mem_symm_apply_iff, ← fastLeaf_eq]

end InvariantGraphs
