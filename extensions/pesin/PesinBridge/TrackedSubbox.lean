import PesinBridge.TrackedWindows
import PesinBridge.TrackedBox
import PesinBridge.FrameDimension
import PesinBridge.TubeLeaf

/-!
# A tracked subbox from the intrinsic spectral hypotheses

Use the given fast disks only to identify their common dimension.
All other chart and orbit data come from the spectral gap on the base.
The physical chart identity along the past is retained in the result.
-/

open Filter Topology Set MeasureTheory Bundle Manifold
open scoped ContDiff Manifold
open SmoothDynamics.Pesin RenormalisationCLT.Pesin RenormalisationCLT.Pesin.Maldonado
open RenormalisationCLT.PesinUnstable.Charts

namespace InvariantGraphs

local notation "I(" d ")" => 𝓘(ℝ, Eu d)

variable {k du : ℕ} {M : Type} [MetricSpace M] [ChartedSpace (Eu k) M]
  [MeasurableSpace M] {α τ a : ℝ}

namespace FastBox

variable {μ : Measure M} {f : M ≃ M}

/-- One uniform comparison estimate, together with real orbit charts
in which all parameter pairs on each plaque obey its tracking bound. -/
structure TrackedBy (b : FastBox μ f τ k du) (α a b₀ K δ t : ℝ) : Prop where
  one_le : 1 ≤ K
  tol : 0 < δ
  fast : max 0 b₀ < a
  tracking : max 0 b₀ < t
  uniform : ∃ J > (0 : ℝ), UniformPatches du (k-du) a b₀ K δ (α / 2) t 1 J
  charts : ∃ s R : ℝ, t < s ∧ s < τ ∧ 0 < R ∧ ∀ x ∈ b.A,
    ∃ (S : GapSequence du (k-du) a b₀ K δ)
      (Φ : ℕ → OpenPartialHomeomorph (Coord du (k-du)) M),
      S.β = α / 2 ∧
      (∀ n, Φ n 0 = f.symm^[n] x ∧ ∃ (c z : M) (J : Coord du (k-du) ≃L[ℝ] Eu k),
        Φ n = affineChart I(k) c z J) ∧
      (∀ u ∈ b.B, b.q (x, u) ∈ Tube f s R x ∧ b.q (x, u) ∈ (Φ 0).target ∧
        ∀ n, let p := S.past ((Φ 0).symm (b.q (x, u))) n
             p ∈ (Φ n).source ∧ Φ n p = f.symm^[n] (b.q (x, u)) ∧
               ‖p‖ ≤ 1 / 2 * Real.exp (-t * n)) ∧
      ∀ u ∈ b.B, ∀ w ∈ b.B, ∀ n : ℕ, S.Tracks t 1 n
        ((Φ 0).symm (b.q (x, u))) ((Φ 0).symm (b.q (x, w)))
  windows : ∀ n : ℕ, b.FiniteTracking α a b₀ K δ t n

/-- The auxiliary rates and the cutoff scale are existential. -/
def HasTracking (b : FastBox μ f τ k du) (α : ℝ) : Prop :=
  ∃ a b₀ K δ t : ℝ, b.TrackedBy α a b₀ K δ t

end FastBox

private theorem tracking_slack {σ s : ℝ} (hσ : max 0 σ < s) (hτa : τ < a) (α : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ε / (α / 2) + ε ≤ s ∧
      max 0 (σ + ε) < s - ε ∧ τ < a - ε := by
  have hc : ContinuousAt (fun e : ℝ => e / (α / 2)) 0 := continuousAt_id.div_const _
  have h₁ : ∀ᶠ e : ℝ in 𝓝 0, e / (α / 2) + e < s :=
    (hc.add continuousAt_id).eventually_lt_const (by simpa using (le_max_left _ _).trans_lt hσ)
  have h₂ : ∀ᶠ e : ℝ in 𝓝 0, max 0 (σ + e) < s - e :=
    (continuousAt_const.max (continuousAt_const.add continuousAt_id)).eventually_lt
      (continuousAt_const.sub continuousAt_id) (by simpa using hσ)
  have h₃ : ∀ᶠ e : ℝ in 𝓝 0, τ < a - e :=
    (continuousAt_const.sub continuousAt_id).eventually_const_lt (by simpa using hτa)
  have hpos : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := self_mem_nhdsWithin
  obtain ⟨e, he, h₁', h₂', h₃'⟩ :=
    (hpos.and ((h₁.and (h₂.and h₃)).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨e, he, h₁'.le, h₂', h₃'⟩

variable [IsManifold I(k) ∞ M] [BorelSpace M] [CompactSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I(k) x)]
    [IsContMDiffRiemannianBundle I(k) ∞ (Eu k) (fun x : M ↦ TangentSpace I(k) x)]
    [IsRiemannianManifold I(k) M]

set_option maxHeartbeats 2400000 in
/-- At an intrinsic positive cut, every fast box contains a positive
subbox with uniform finite-time comparison estimates and genuine
backward tracking. No choice of an adapted frame is an input. -/
theorem exists_tracked_subbox (f : C1PlusHolderDiffeo I(k) M α)
    (μ : Measure M) [IsProbabilityMeasure μ] (he : Ergodic f μ)
    (hτ : 0 < τ) (hτa : τ < a)
    (hg : ∀ᵐ x ∂μ, IsLeast (exponentsAt I(k) f x ∩ Ici τ) a)
    (hbase : ∀ᵐ x ∂μ, ∃ L : ImmersedLeaf I(k) M α, L.dim = du ∧
      FastDisk I(k) f.toHomeomorph.toEquiv τ x L)
    (b : FastBox μ f.toHomeomorph.toEquiv τ k du) :
    ∃ c : FastBox μ f.toHomeomorph.toEquiv τ k du, c.A ⊆ b.A ∧ c.B ⊆ b.B ∧ c.D = b.D ∧
      c.π = b.π ∧ c.ρ = b.ρ ∧ c.q = b.q ∧ c.R = b.R ∧ c.HasTracking α := by
  obtain ⟨σ, hσ, hgap⟩ := exists_gap_below_cut f μ he hτ hτa hg
  obtain ⟨s, hσs, hsτ⟩ := exists_between (max_lt hτ hσ)
  obtain ⟨ε, hε, hs, htrack, hhi⟩ := tracking_slack hσs hτa α
  have hlo : σ + 2 * ε ≤ τ := by linarith [(le_max_right _ _).trans_lt htrack]
  have hfast := htrack.trans ((sub_lt_self _ hε).trans (hsτ.trans hhi))
  obtain ⟨g, hgm, hmetric⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(k) ∞ (Eu k) (fun x : M ↦ TangentSpace I(k) x)).exists_contMDiff
  let : IsContinuousRiemannianBundle (Eu k) (fun x : M ↦ TangentSpace I(k) x) :=
    ⟨g, hgm.continuous, hmetric⟩
  obtain ⟨x₀, _⟩ := nonempty_of_measure_ne_zero b.pos.ne'
  let : Nonempty M := ⟨x₀⟩
  obtain ⟨C⟩ := exists_collaredTangentAtlas I(k) μ
  let J := ContinuousLinearEquiv.refl ℝ (Eu k)
  obtain ⟨u, v, _, hdim, hD⟩ :=
    exists_gap_frames f.toDiffeomorph μ he (hσ.trans hτa) hgap C.coordinates J
  obtain ⟨D⟩ := hD ε hε
  have hreg : ∀ᵐ x ∂μ, x ∈ D.data.reg := ae_iff.mpr D.data.measure_reg_compl
  have hu : u = du := by
    obtain ⟨x, hx, L, hL, hd⟩ := (hreg.and hbase).exists
    exact (hd.dim_eq_frame D hlo hhi ⟨x, hx⟩).symm.trans hL
  subst u
  have hv : v = k - du := by omega
  subst v
  obtain ⟨K, δ, L, R, hK, hδ, hL, hR, hp, c, hA, hB, hD', hπ, hρ, hq, hr, hsmall, hseq⟩ :=
    D.exists_tube_tracked_box_of_bound (show (0 : ℝ) < 1 / 2 by norm_num)
      f.holder f.β_pos f.β_le_one hs hsτ hfast htrack b
  refine ⟨c, hA, hB, hD', hπ, hρ, hq, hr, a - ε, σ + ε, K, δ, s - ε,
    hK, hδ, hfast, htrack, ⟨L, hL, hp⟩, ⟨s, R, sub_lt_self _ hε, hsτ, hR, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨hx', S, hβ, hT⟩ := hseq x hx
    have hm {y : M} := hT.mem_target (y := y)
    have ht {y w : M} := hT.tracks (y := y) (w := w)
    obtain ⟨_, _, _, _, Z, hz⟩ := hT
    let Φ := fun n : ℕ => D.chart (Z.x (-(n : ℤ)))
    have hzero : Φ 0 = D.chart ⟨x, hx'⟩ := by simp only [Φ, Nat.cast_zero, neg_zero, Z.center]
    refine ⟨S, Φ, hβ, ?_, ?_, ?_⟩
    · intro n
      refine ⟨(D.chart_zero _).trans (Z.past_center n), ?_⟩
      exact ⟨C.centre (C.pick _), _, D.coord _, rfl⟩
    · intro u hu
      rw [hzero]
      have hmem := hsmall x hx u hu
      refine ⟨hmem, hm hmem, fun n => ?_⟩
      obtain ⟨he, heq, hd⟩ := hz _ hmem n
      exact ⟨Z.dom _ (Metric.ball_subset_closedBall he), heq, hd.trans
        (mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 / 2 ≤ 1 / 2) (Real.exp_pos _).le)⟩
    · intro u hu w hw n
      rw [hzero]
      intro i hi
      exact (ht (hsmall x hx u hu) (hsmall x hx w hw) n i hi).trans
        (mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ≤ 1) (Real.exp_pos _).le)
  · intro n
    refine c.finiteTracking_of_slack ?_ n
    intro x hx
    obtain ⟨hx', S, hβ, hT⟩ := hseq x hx
    let z : D.data.reg := ⟨x, hx'⟩
    refine ⟨S, D.chart z, hβ, D.chart_zero z,
      ⟨C.centre (C.pick z), z, D.coord z, rfl⟩, ?_⟩
    intro u hu
    have hmem := hsmall x hx u hu
    refine ⟨hT.mem_target hmem, fun i => ?_⟩
    obtain ⟨_, _, _, _, _, hz⟩ := hT
    exact (hz _ hmem i).2.2.trans
      (mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 / 2 ≤ 1 / 4) (Real.exp_pos _).le)

end InvariantGraphs
