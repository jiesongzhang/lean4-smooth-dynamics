import PesinBridge.FastFubini
import PesinBridge.TubeCountable
import PesinBridge.FiberDomination

/-!
# From a leafwise Fubini property to absolute continuity on atoms

After discarding a Borel null set the labels meeting any fast leaf are
countable. Thus a test set that is null separately on each atom is
leafwise null there. Disintegration with an s-finite reference kernel
then handles test sets varying with the atom.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped MeasureTheory
open SmoothDynamics.ConditionalPlaques RenormalisationCLT.Pesin

namespace InvariantGraphs

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {μ : Measure X} {f : X ≃ X} {t : ℝ} {du : ℕ}

theorem FastFubini.null_on_fibers {Y : Type*} {a : X → Y} (h : FastFubini μ f t du)
    (hin : ∀ᵐ x ∂μ, ∃ r : ℝ, 0 < r ∧ Tube f t r x ⊆ {y | a y = a x})
    (D : Set X) (hD : MeasurableSet D)
    (hz : ∀ b : Y, (μH[(du : ℝ)] : Measure X) (D ∩ {y | a y = b}) = 0) : μ D = 0 := by
  obtain ⟨N, hN, hm, hzero⟩ := exists_measurable_superset_of_null (ae_iff.mp hin)
  have he : D =ᵐ[μ] D ∩ Nᶜ := by
    filter_upwards [show ∀ᵐ x ∂μ, x ∈ Nᶜ from ae_iff.mpr (by simpa using hzero)] with x hx
    exact ⟨fun h => ⟨h, hx⟩, fun h => h.1⟩
  rw [measure_congr he]
  apply h _ (hD.inter hm.compl)
  intro x
  have hc := countable_fast_labels f t x a Nᶜ (fun z hz => by
    by_contra hn
    exact hz (hN hn))
  have hs : (D ∩ Nᶜ) ∩ FastLeaf f t x ⊆
      ⋃ b ∈ a '' (Nᶜ ∩ FastLeaf f t x), D ∩ {y | a y = b} := by
    rintro y ⟨⟨hy, hn⟩, hl⟩
    exact mem_iUnion₂.mpr ⟨a y, ⟨y, ⟨hn, hl⟩, rfl⟩, hy, rfl⟩
  exact measure_mono_null hs ((measure_biUnion_null_iff hc).mpr fun b _ => hz b)

theorem FastFubini.law_ac [Nonempty X] [IsProbabilityMeasure μ]
    {P : MeasurablePartition X} {K : Kernel (ℕ → Bool) X} [IsSFiniteKernel K]
    (h : FastFubini μ f t du) (p : FastAtoms μ f t P)
    (hk : ∀ᵐ x ∂μ, K (P.index x) = (μH[(du : ℝ)] : Measure X).restrict (P.atom x)) :
    ∀ᵐ x ∂μ, law μ P.index x ≪ (μH[(du : ℝ)] : Measure X) :=
  law_ac_of_fiber_domination (P := P) hk (h.null_on_fibers (a := P.index) p.inner)

end InvariantGraphs
