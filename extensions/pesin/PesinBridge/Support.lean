import PesinBridge.Spectrum
import RenormalisationCLT.Pesin.Defs.Lyapunov

/-!
# Support of the tangent multiplicities

The one-sided derivative exponents along an observation are precisely the
indices of its nontrivial two-sided tangent spaces. A single full-measure
set works for every splitting and every real index.
-/

open Filter MeasureTheory ErgodicTheory Module Bundle Manifold
open SmoothDynamics.ExactFlags SmoothDynamics.MatrixFlags SmoothDynamics.Frame
open RenormalisationCLT.Pesin

namespace SmoothDynamics.Pesin

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "R(" d "," N ")" => (fun x : N => TangentSpace I(d) x)

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {T : X ≃ᵐ X} {d : ℕ} {N : Type} [MetricSpace N] [MeasurableSpace N]
  [ChartedSpace E(d) N] [IsManifold I(d) 1 N] [RiemannianBundle R(d,N)]
  [CompactSpace N] [BorelSpace N] {φ : X → N} {F : N ≃ N}

/-- The support comparison uses only measurable equivariance of the observation. -/
theorem ae_rank_support (u : Choice d N) (hT : Ergodic T μ)
    (hF : ContMDiff I(d) I(d) 1 F) (hi : ContMDiff I(d) I(d) 1 F.symm)
    (hm : Measurable φ) (hφ : Function.Semiconj φ T F) :
    ∀ᵐ x ∂μ, ∀ W, TangentSplitting d F (φ x) W → ∀ a : ℝ,
      a ∈ exponentsAt I(d) F (φ x) ↔ 0 < finrank ℝ (W a) := by
  obtain ⟨hdet, hmeas, hint, hinv⟩ := gen_spec u F hF hi hm μ
  filter_upwards [ae_flags hT (gen u F ∘ φ) hdet hmeas hint hinv,
    isUltrametricGrowth_lambdaBar hT hdet hmeas hint hinv] with x hx hg
  obtain ⟨U, ht, hind, hp, hr, hs⟩ := hx
  have hU : Regular T (gen u F ∘ φ) x U := ⟨hg, ht, hind, hp, hr, hs⟩
  have hV := pull_regular u hF hi hφ hU
  intro W hW a
  have he : W a = pull u (φ x) U a := by
    ext v
    exact (hW.test a v).trans (hV.test a v).symm
  rw [he, rank_pull, Nat.pos_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
  let Q := u.e (φ x)
  constructor
  · rintro ⟨v, hv, hva⟩
    have hv' : Q v ≠ 0 := mt Q.map_eq_zero_iff.mp hv
    obtain ⟨r, _, hfr, _⟩ := hU.rates _ hv'
    have hrv := (forward_rate_iff u hF hφ x v r).mp hfr
    have hlim : lambdaBar (gen u F ∘ φ) T x (Q v) = a :=
      hfr.2.limsup_eq.trans (tendsto_nhds_unique hrv.2 hva)
    exact (hU.mem_spectrum a).mp (hlim ▸ lambdaBar_mem_lyapunovSpectrum hg hv')
  · intro hn
    obtain ⟨v, hvm, hv⟩ := (U a).ne_bot_iff.mp hn
    refine ⟨Q.symm v, mt Q.symm.map_eq_zero_iff.mp hv, ?_⟩
    have h := (hU.pure a v hvm hv).1
    have hq : u.e (φ x) (Q.symm v) = v := Q.apply_symm_apply v
    exact ((forward_rate_iff u hF hφ x (Q.symm v) a).mp (by rwa [hq])).2

end SmoothDynamics.Pesin
