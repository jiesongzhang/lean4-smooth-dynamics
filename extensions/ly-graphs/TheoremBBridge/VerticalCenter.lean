import TheoremBBridge.VerticalPlane

/-!
# Vertical spectrum at a center graph in dimension five

Only the base spectrum and the identity of the center ray are prescribed.
The slow exponent for the vertical formula is forced to be −(a+c).
-/

open MeasureTheory Manifold Bundle Filter Module Set
open SmoothDynamics.Frame SmoothDynamics.GrowthTransport
open scoped Topology Manifold

namespace LedrappierYoung.Vertical

noncomputable section

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "TX(" d "," N ")" => (fun z : N => TangentSpace I(d) z)

open InvariantGraphs

variable {N M : Type} [MetricSpace N] [ChartedSpace E(5) N] [RiemannianBundle TX(5,N)]
    [MetricSpace M] [ChartedSpace E(3) M] [RiemannianBundle TX(3,M)]
    {proj : N → M} {φ : M → N} {J : ∀ x : M, TangentSpace I(3) x → N} {a c : ℝ}

/-- A graph value is represented by a vector in the pure center space. -/
def CenterRay (f : M ≃ M) (J : ∀ x : M, TangentSpace I(3) x → N)
    (φ : M → N) (c : ℝ) (x : M) : Prop :=
  ∃ v : TangentSpace I(3) x, v ≠ 0 ∧ J x v = φ x ∧
    HasRate (tangentNorm 3 f x v) c ∧ HasRate (tangentNorm 3 f.symm x v) (-c)

/-- Two intrinsic exponents and the restricted operator rate at the same point. -/
structure CenterVertical (F : N ≃ N) (proj : N → M) (z : N) (a c : ℝ) : Prop where
  rates : verticalRates 5 3 F proj z = {-(a+c)-c, a-c}
  growth : VerticalGrowth 5 3 F proj z (a-c)
  opRate : HasRate (verticalOpNorm 5 3 F proj z) (a-c)

omit [RiemannianBundle TX(3,M)] in
theorem CenterVertical.hvert {F : N ≃ N} {z : N}
    (h : CenterVertical F proj z a c) (hc : 0 < c) :
    ∃ s : ℝ, s < -a ∧ verticalRates 5 3 F proj z = {s-c, a-c} :=
  ⟨-(a+c), by linarith, h.rates⟩

variable [MeasurableSpace N] [BorelSpace N] [CompactSpace N] [IsManifold I(5) 1 N]
    [IsContinuousRiemannianBundle E(5) TX(5,N)]
    [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [IsManifold I(3) 1 M]
    [IsContinuousRiemannianBundle E(3) TX(3,M)]
    {F : N ≃ᵐ N} {f : M ≃ᵐ M} {ν : Measure N} [IsProbabilityMeasure ν]
    {μ : Measure M} [IsProbabilityMeasure μ]

/-- In particular the two vertical rates and the restricted norm growth
follow from tangent equivariance, without a separate slope cocycle. -/
theorem RayProjection.center_of_returns
    (P : RayProjection 5 3 proj J) (h : RayAction 3 F.toEquiv f.toEquiv J)
    (he : Ergodic f μ) (heF : Ergodic F ν) (hφ : MeasurePreserving φ μ ν)
    (hf : ContMDiff I(3) I(3) 1 f) (hi : ContMDiff I(3) I(3) 1 f.symm)
    (hF : ContMDiff I(5) I(5) 1 F) (hFi : ContMDiff I(5) I(5) 1 F.symm)
    (hp : ContMDiff I(5) I(3) 1 proj)
    (hs : ∀ᵐ x ∂μ, Function.Surjective (mfderiv I(5) I(3) proj (φ x)))
    (hc : 0 < c) (ha : c < a) (hb : RatesRealized 3 μ f (centerBaseRates a c))
    (hcenter : ∀ᵐ x ∂μ, CenterRay f.toEquiv J φ c x)
    (hr : ∀ᵐ x ∂μ, BoundedReturns 5 3 J f x)
    (hri : ∀ᵐ x ∂μ, BoundedReturns 5 3 J f.symm x) :
    ∀ᵐ x ∂μ, CenterVertical F.toEquiv proj (φ x) a c := by
  have hstrict : StrictAnti (centerBaseRates a c) := by
    rw [Fin.strictAnti_iff_succ_lt]
    intro i
    fin_cases i
    · exact ha
    · change -(a+c) < c
      linarith
  obtain ⟨_, _, S⟩ := hb.simple_spectrum hstrict he hf hi
  filter_upwards [hφ.quasiMeasurePreserving.ae (ae_extremal heF hF hFi),
    S.full, hs, hcenter, hr, hri] with x hx hx' hsur hcen hret hreti
  obtain ⟨v, hv, hφx, hvc, hvci⟩ := hcen
  obtain ⟨u, hu, hua, huai⟩ := (S.rates x hx').realized 0
  obtain ⟨w, hw, hws, hwsi⟩ := (S.rates x hx').realized 2
  rw [← hφx] at hx hsur ⊢
  have h1 := P.vertical_rate h hf hi hF hFi hp hret hreti hx hv hw hvc hvci hws hwsi
    (show -(a+c) ≠ c by linarith)
  have h2 := P.vertical_rate h hf hi hF hFi hp hret hreti hx hv hu hvc hvci hua huai ha.ne'
  obtain ⟨hspec, hg⟩ := exhaust_vertical_plane (vertical_rank rfl hsur) h1 h2
    (show -(a+c)-c < a-c by linarith)
  exact ⟨hspec, hg, opNorm_rate hg h2⟩

/-- A measurable bound is allowed to diverge near exceptional base points.
The inequality need only hold almost everywhere. -/
def UnitBound (d k : ℕ) {N M : Type} [MetricSpace N] [ChartedSpace E(d) N]
    [RiemannianBundle TX(d,N)] [MetricSpace M] [ChartedSpace E(k) M]
    [RiemannianBundle TX(k,M)] [MeasurableSpace M]
    (μ : Measure M) (J : ∀ x : M, TangentSpace I(k) x → N) : Prop :=
  ∃ K : M → ℝ, Measurable K ∧
    ∀ᵐ x ∂μ, ∀ u, ‖u‖ = 1 → ‖rayDerivative d (J x) u‖ ≤ K x

theorem RayProjection.center
    (P : RayProjection 5 3 proj J) (h : RayAction 3 F.toEquiv f.toEquiv J)
    (he : Ergodic f μ) (heF : Ergodic F ν) (hφ : MeasurePreserving φ μ ν)
    (hf : ContMDiff I(3) I(3) 1 f) (hi : ContMDiff I(3) I(3) 1 f.symm)
    (hF : ContMDiff I(5) I(5) 1 F) (hFi : ContMDiff I(5) I(5) 1 F.symm)
    (hp : IsSubmersion I(5) I(3) 1 proj)
    (hc : 0 < c) (ha : c < a) (hb : RatesRealized 3 μ f (centerBaseRates a c))
    (hcenter : ∀ᵐ x ∂μ, CenterRay f.toEquiv J φ c x)
    (hbound : UnitBound 5 3 μ J) :
    ∀ᵐ x ∂μ, CenterVertical F.toEquiv proj (φ x) a c := by
  obtain ⟨K, hK, hk⟩ := hbound
  have hi' : Ergodic f.symm μ := Ergodic.symm he
  exact P.center_of_returns h he heF hφ hf hi hF hFi hp.contMDiff
    (.of_forall fun _ => surjective_mfderiv hp _) hc ha hb hcenter
    (ae_boundedReturns he.toMeasurePreserving hK hk)
    (ae_boundedReturns hi'.toMeasurePreserving hK hk)

/-- The graph list is explicit, including the fastest inverse rate. -/
theorem lift_exact (he : Ergodic F ν) (hproj : MeasurePreserving proj ν μ)
    (hφ : MeasurePreserving φ μ ν) (hfac : Function.Semiconj proj F f)
    (hf : ContMDiff I(3) I(3) 1 f) (hi : ContMDiff I(3) I(3) 1 f.symm)
    (hF : ContMDiff I(5) I(5) 1 F) (hFi : ContMDiff I(5) I(5) 1 F.symm)
    (hp : IsSubmersion I(5) I(3) 1 proj) (hb : RatesRealized 3 μ f (centerBaseRates a c))
    (hv : ∀ᵐ x ∂μ, CenterVertical F.toEquiv proj (φ x) a c) :
    RatesRealized 5 ν F (centerGraphRates a c (a+2*c)) := by
  have he' := hproj.ergodic_of_ergodic_semiconj he f.measurable hfac
  obtain ⟨_, _, _, _, _, R⟩ := derivative_splitting (SmoothDynamics.Frame.choose 5 N) he hF hFi
  obtain ⟨_, _, _, _, _, Q⟩ := derivative_splitting (SmoothDynamics.Frame.choose 3 M) he' hf hi
  have S := R.tangent_spectrum hF hFi
  have H := Q.tangent_spectrum hf hi
  have hbase := H.realized_iff.mp hb
  have hgraph := S.spectrum_union H he hproj hF hFi hf hi hp hfac
  obtain ⟨x, hx, hx'⟩ := ((hφ.quasiMeasurePreserving.ae hgraph).and hv).exists
  apply S.realized_iff.mpr
  rw [hx, hx'.rates]
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact .inl (hbase (mem_range_self 0))
  · exact .inr (mem_insert_of_mem _ (mem_singleton _))
  · exact .inl (hbase (mem_range_self 1))
  · exact .inl (hbase (mem_range_self 2))
  · change -(a+2*c) ∈ _
    rw [show -(a+2*c) = -(a+c)-c by ring]
    exact .inr (mem_insert _ _)

end
end LedrappierYoung.Vertical
