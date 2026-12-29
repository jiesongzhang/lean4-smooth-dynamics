module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Representation
import Mathlib.Probability.Kernel.CondDistrib

/-!
# Measurable representatives of almost all fibers

A Markov kernel on a standard Borel space admits a jointly measurable
sampler driven by a uniform variable. Fubini gives a single value of
that variable which works for almost every label. Applying this to the
conditional law of the identity selects representatives of the fibers
inside any prescribed conull set.
-/

@[expose] public section

open MeasureTheory MeasurableSpace ProbabilityTheory Set Filter unitInterval Function
open scoped ProbabilityTheory

namespace InvariantGraphs

variable {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y]

/-- A property holding almost surely under a joint law can be realized
by a measurable section over almost every first coordinate. The predicate
itself need not be measurable. -/
theorem measurable_anchor_of_compProd {ν : Measure Y} [SFinite ν]
    {κ : Kernel Y X} [IsMarkovKernel κ] {p : Y × X → Prop}
    (hp : ∀ᵐ z ∂ν ⊗ₘ κ, p z) :
    ∃ b : Y → X, Measurable b ∧ ∀ᵐ y ∂ν, p (y, b y) := by
  obtain ⟨s, hsub, hs, hzero⟩ := exists_measurable_superset_of_null (ae_iff.mp hp)
  have hfull : ∀ᵐ z ∂ν ⊗ₘ κ, z ∈ sᶜ := ae_iff.mpr (by simpa using hzero)
  obtain ⟨g, hg, hlaw⟩ := κ.exists_measurable_map_eq_unitInterval
  have hgood : ∀ᵐ y ∂ν, ∀ᵐ t : I ∂volume, (y, g y t) ∈ sᶜ := by
    filter_upwards [Measure.ae_ae_of_ae_compProd hfull] with y hy
    rw [← hlaw y] at hy
    exact ae_of_ae_map hg.of_uncurry_left.aemeasurable hy
  have hmeas : MeasurableSet {z : Y × I | (z.1, g z.1 z.2) ∈ sᶜ} :=
    (measurable_fst.prodMk hg) hs.compl
  obtain ⟨t, ht⟩ := ((Measure.ae_ae_comm
    (p := fun y t => (y, g y t) ∈ sᶜ) hmeas).mp hgood).exists
  refine ⟨fun y => g y t, hg.of_uncurry_right, ?_⟩
  filter_upwards [ht] with y hy
  exact by_contra fun hn => hy (hsub hn)

/-- Choose one measurable representative in almost every fiber of a
standard Borel label, satisfying a prescribed almost sure condition. -/
theorem measurable_anchor [StandardBorelSpace Y] {μ : Measure X} [IsProbabilityMeasure μ]
    {a : X → Y} {p : X → Prop} (ha : Measurable a) (hp : ∀ᵐ x ∂μ, p x) :
    ∃ b : Y → X, Measurable b ∧ ∀ᵐ y ∂μ.map a, a (b y) = y ∧ p (b y) := by
  apply measurable_anchor_of_compProd (κ := condDistrib id a μ)
    (p := fun z => a z.2 = z.1 ∧ p z.2)
  rw [compProd_map_condDistrib ha.aemeasurable measurable_id.aemeasurable]
  have he : MeasurableEmbedding (fun x => (a x, x)) :=
    (ha.prodMk measurable_id).measurableEmbedding (fun _ _ h => congrArg Prod.snd h)
  exact he.ae_map_iff.mpr (hp.mono fun _ hx => ⟨rfl, hx⟩)

end InvariantGraphs
