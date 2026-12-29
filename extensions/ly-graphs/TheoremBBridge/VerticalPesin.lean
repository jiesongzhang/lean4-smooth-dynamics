import TheoremBBridge.VerticalAtlas
import TheoremBBridge.VerticalChord

/-!
# Projectivized dynamics as a C¹⁺ᵝ diffeomorphism

The localized estimates on the derivative supply the Hölder bounds
for the projective map and its inverse in Pesin's format.
-/

open MeasureTheory Manifold Bundle Filter Module Set
open SmoothDynamics.Frame SmoothDynamics.GrowthTransport
open scoped Topology Manifold

namespace LedrappierYoung.Vertical

noncomputable section

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "TX(" d "," N ")" => (fun z : N => TangentSpace I(d) z)


open scoped ContDiff
open RenormalisationCLT.Pesin
section Holder
variable {N : Type} [MetricSpace N] {d : ℕ} [ChartedSpace E(d) N] {β : ℝ}

theorem holder_of_chart {g : N → N} (hg : ContMDiff I(d) I(d) 1 g) (h : ChartHolder d g β) :
    IsC1PlusHolder I(d) I(d) β g := by
  apply isC1PlusHolder_iff_locHolderAt.mpr
  refine ⟨hg, fun x => ?_⟩
  obtain ⟨C,hC,U,hU,_,hn⟩ := h.local_estimate x (g x) x (mem_chart_source _ _) (mem_chart_source _ _)
  refine ⟨C,hC.le,U,hU, fun a ha b hb => ?_⟩
  have ht := hn _ ha _ hb
  rw [dist_eq_norm] at ht
  exact ht

variable [IsManifold I(d) ∞ N] [MeasurableSpace N] [BorelSpace N]

def pesin_of_chart (T : N ≃ₘ^1⟮I(d),I(d)⟯ N) (h : ChartHolder d T β) (hb : β ≤ 1) :
    C1PlusHolderDiffeo I(d) N β where
  toDiffeomorph := T
  β_pos := h.pos
  β_le_one := hb
  holder := holder_of_chart T.contMDiff h
  holder_symm := holder_of_chart T.symm.contMDiff
    (h.inverse (T := T.toHomeomorph.toMeasurableEquiv) T.contMDiff T.symm.contMDiff)
end Holder

namespace ProjectiveModel
variable {d k : ℕ} {N M : Type} [MetricSpace M] [ChartedSpace E(k) M]
    [IsManifold I(k) ∞ M] [RiemannianBundle TX(k,M)]
    [MetricSpace N] [ChartedSpace E(d) N]
    {J : ∀ x : M, TangentSpace I(k) x → N} {proj : N → M}

variable [IsManifold I(d) ∞ N] [MeasurableSpace N] [BorelSpace N] {β : ℝ}

def pesin (P : ProjectiveModel d k 2 proj J) (f : M ≃ₘ^2⟮I(k), I(k)⟯ M)
    (hf : IsContMDiffHolder I(k) I(k) 2 β f) (hb : 0 < β) (hb' : β ≤ 1) :
    C1PlusHolderDiffeo I(d) N β :=
  pesin_of_chart (P.one.diffeo f) (P.chart_holder f hf hb hb') hb'

theorem pesin_action (P : ProjectiveModel d k 2 proj J) (f : M ≃ₘ^2⟮I(k), I(k)⟯ M)
    (hf : IsContMDiffHolder I(k) I(k) 2 β f) (hb : 0 < β) (hb' : β ≤ 1) :
    RayAction k (P.pesin f hf hb hb').toHomeomorph.toEquiv f.toEquiv J :=
  P.one.diffeo_action f

theorem pesin_factor (P : ProjectiveModel d k 2 proj J) (f : M ≃ₘ^2⟮I(k), I(k)⟯ M)
    (hf : IsContMDiffHolder I(k) I(k) 2 β f) (hb : 0 < β) (hb' : β ≤ 1) :
    Function.Semiconj proj (P.pesin f hf hb hb') f :=
  P.bundle.semiconj (f.contMDiff.of_le (by decide)) (f.symm.contMDiff.of_le (by decide))
    (P.pesin_action f hf hb hb')

end ProjectiveModel
end
end LedrappierYoung.Vertical
