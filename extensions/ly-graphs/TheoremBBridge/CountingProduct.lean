import TheoremBBridge.CountingIncidence

/-!
# Dimension addition via transverse finite observations

For a center x, keep all forward words appearing near x on the good
patch and likewise all backward words. The sets may depend on x through
both halves of the orbit. Neither set needs to be an atom of a coarsening.

Inside one past atom the backward word is fixed. Transversality thus
controls the diameter of points seeing a common forward word. This gives
the mass rate of the forward set under the marginal distribution. Use
the same argument in reverse, then apply the counting lemma with the
product of the two marginals as reference measure.
-/

open MeasureTheory Filter Metric Set
open SmoothDynamics.GrowthTransport SmoothDynamics.LocalDimension
open SmoothDynamics.ConditionalPlaques SmoothDynamics.ConditionalTower
open LedrappierYoung
open scoped Topology ENNReal

namespace InvariantGraphs.TwoSided.Counting

variable {X : Type} [MetricSpace X] {S : Set X} {r s : ℕ → ℝ} {χ d e : ℝ}

/-- A pair of nearby witnesses to a relation. The witnesses may lie on
different stable or unstable plaques from the centers. -/
def Match (S : Set X) (r : ℝ) (L : X → X → Prop) (x z : X) : Prop :=
  ∃ u ∈ S, dist u x < r ∧ ∃ v ∈ S, dist v z < r ∧ L u v

/-- Shared forward and backward names near the centers force the centers
to be close. The two pairs of witnesses may be chosen independently. -/
def TransverseAt (S : Set X) (r s : ℝ) (F G : X → X → Prop) : Prop :=
  ∀ x ∈ S, ∀ z ∈ S, Match S r F x z → Match S r G x z → dist z x < s

theorem TransverseAt.swap {r s : ℝ} {F G : X → X → Prop}
    (h : TransverseAt S r s F G) : TransverseAt S r s G F :=
  fun x hx z hz hg hf => h x hx z hz hf hg

variable [MeasurableSpace X] {P Q : ℕ → Block X} {μ : Measure X} [IsProbabilityMeasure μ]

/-- The union of all word classes seen near a center. -/
def seen (S : Set X) (P : Block X) (r : ℝ) (x : X) : Set X :=
  {y | ∃ u ∈ S, dist u x < r ∧ P.read y = P.read u}

theorem match_seen {P : Block X} {r : ℝ} {x z y : X}
    (hx : y ∈ seen S P r x) (hz : y ∈ seen S P r z) :
    Match S r (fun a b => P.read a = P.read b) x z := by
  obtain ⟨u, hu, hux, he⟩ := hx
  obtain ⟨v, hv, hvz, he'⟩ := hz
  exact ⟨u, hu, hux, v, hv, hvz, he.symm.trans he'⟩

variable [BorelSpace X]

/-- Joint measurability holds even without measurability of the patch,
since the possible word values form a finite alphabet. -/
theorem seen_joint (S : Set X) (P : Block X) (r : ℝ) :
    MeasurableSet {t : X × X | t.2 ∈ seen S P r t.1} := by
  let U (i : P.I) := ⋃ u ∈ S ∩ P.read ⁻¹' {i}, ball u r
  have ho (i : P.I) : IsOpen (U i) := isOpen_biUnion fun _ _ => isOpen_ball
  suffices {t : X × X | t.2 ∈ seen S P r t.1} = ⋃ i, U i ×ˢ (P.read ⁻¹' {i}) from
    this ▸ .iUnion fun i => (ho i).measurableSet.prod (P.meas (measurableSet_singleton _))
  ext t
  constructor
  · rintro ⟨u, hu, hd, he⟩
    exact mem_iUnion.mpr ⟨P.read u, mem_iUnion₂.mpr ⟨u, ⟨hu, rfl⟩,
      mem_ball.mpr ((dist_comm _ _).trans_lt hd)⟩, he⟩
  · intro h
    obtain ⟨i, hi, he⟩ := mem_iUnion.mp h
    obtain ⟨u, ⟨hu, hP⟩, hd⟩ := mem_iUnion₂.mp hi
    exact ⟨u, hu, (dist_comm _ _).trans_lt (mem_ball.mp hd), Eq.trans he (Eq.symm hP)⟩

omit [MetricSpace X] [BorelSpace X] in
private theorem measurable_rate {f : ℕ → X → ℝ} {a : ℝ} (hf : ∀ n, Measurable (f n)) :
    MeasurableSet {x | HasRate (fun n => f n x) a} := by
  have hp : MeasurableSet {x | ∀ᶠ n in atTop, 0 < f n x} := by
    rw [show {x | ∀ᶠ n in atTop, 0 < f n x} =
      ⋃ N : ℕ, ⋂ n ≥ N, {x | 0 < f n x} by ext; simp only [mem_ofPred_eq, mem_iUnion,
        mem_iInter, eventually_atTop]]
    exact .iUnion fun _ => .iInter fun n => .iInter fun _ =>
      measurableSet_lt measurable_const (hf n)
  exact hp.inter (measurableSet_tendsto (l := atTop) (𝓝 a) fun n =>
    (hf n).log.const_mul (n : ℝ)⁻¹)

/-- The geometric hypothesis, applied only eventually on one patch S. -/
def Transverse (S : Set X) (P Q : ℕ → Block X) (r s : ℕ → ℝ) : Prop :=
  ∀ᶠ n in atTop, TransverseAt S (r n) (s n)
    (fun a b => (P n).read a = (P n).read b) (fun a b => (Q n).read a = (Q n).read b)

variable [SecondCountableTopology X] [StandardBorelSpace X] {A B : Label X}

/-- The mass of all words near x, including words which do not occur
on its conditional plaque, has the conditional dimension rate. -/
theorem Transverse.half (H : Transverse S P Q r s) (hS : MeasurableSet S)
    (hχ : 0 < χ) (hr : HasRate r (-χ)) (hs : HasRate s (-χ))
    (ha : ∀ n, (Q n).space.comap (Q n).read ≤ A.alg)
    {a : ℝ} (hp : ∀ᵐ x ∂μ, HasRate (fun n => (P n).mass A.l μ x) a ∧
      HasRate (fun n => μ.real ((P n).cell x)) a)
    (hd : ∀ᵐ x ∂μ, HasLocalDimension (A.law μ x) x d) :
    ∀ᵐ x ∂μ, x ∈ S → HasRate (fun n => μ.real (seen S (P n) (r n) x)) (d * -χ) := by
  let R n := seen S (P n) (r n)
  have hm (n : ℕ) : Measurable fun x => μ.real (R n x) :=
    (measurable_measure_prodMk_left (ν := μ) (seen_joint S (P n) (r n))).ennreal_toReal
  let E := {x | x ∈ S → HasRate (fun n => μ.real (R n x)) (d * -χ)}
  have hE : MeasurableSet E := by
    simp only [E, imp_iff_not_or]
    exact hS.compl.union (measurable_rate hm)
  rw [ae_iff]
  change μ Eᶜ = 0
  rw [← (A.disintegration μ).total _ hE.compl]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [ae_ae_condExpKernel A.le hp, ae_ae_condExpKernel A.le hd,
    ae_same_label (μ := μ) A.meas] with x hpx hdx hx
  let σ := law μ A.l x
  let D := S ∩ {z | A.l z = A.l x}
  have HI : Incidence D (fun n => (P n).read) (fun n => (P n).read) R r s := by
    refine ⟨hS.inter (A.meas (measurableSet_singleton _)), fun n => (P n).meas,
      fun n => (P n).meas, fun n => seen_joint _ _ _, ?_, ?_⟩
    · exact .of_forall fun _ _ _ u hu hdist _ he => ⟨u, hu.1, hdist, he⟩
    filter_upwards [H, hr.1] with n hn hn'
    intro u hu v hv y hy hz
    have hq : Measurable[A.alg] (Q n).read := measurable_iff_comap_le.mpr (ha n)
    exact hn u hu.1 v hv.1 (match_seen hy hz)
      ⟨u, hu.1, by simpa only [dist_self] using hn', v, hv.1,
       by simpa only [dist_self] using hn', hq.factorsThrough (hu.2.trans hv.2.symm)⟩
  have hw : ∀ᵐ z ∂σ, HasRate (fun n => ratio σ μ (P n).read (P n).read z) 0 := by
    filter_upwards [hpx, hx] with z hz he
    have hq := hz.1
    unfold Block.mass at hq
    rw [law_eq_of_label_eq (μ := μ) he] at hq
    have hf := hz.2.div hq
    rw [sub_self] at hf
    exact hf
  have hl : ∀ᵐ z ∂σ, HasLocalDimension σ z d := by
    filter_upwards [hdx, hx] with z hz he
    rw [A.constant μ z x he] at hz
    exact hz
  refine ae_iff.mp (show ∀ᵐ z ∂σ, z ∈ E from ?_)
  filter_upwards [hx, HI.rate hχ hr hs hw hl] with z he hz
  exact fun hzs => hz ⟨hzs, he⟩

omit [StandardBorelSpace X] [SecondCountableTopology X] in
/-- Transverse observation sets give an incidence comparison with the
product of the two marginal distributions. -/
theorem Transverse.joint (H : Transverse S P Q r s) (hS : MeasurableSet S) :
    Incidence S (fun n x => ((P n).read x, (Q n).read x))
      (fun n (y : X × X) => ((P n).read y.1, (Q n).read y.2))
      (fun n x => seen S (P n) (r n) x ×ˢ seen S (Q n) (r n) x) r s := by
  refine ⟨hS, fun n => (P n).meas.prodMk (Q n).meas,
    fun n => ((P n).meas.comp measurable_fst).prodMk ((Q n).meas.comp measurable_snd),
    ?_, ?_, ?_⟩
  · intro n
    have h₁ : Measurable fun t : X × (X × X) => (t.1, t.2.1) :=
      measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    have h₂ : Measurable fun t : X × (X × X) => (t.1, t.2.2) :=
      measurable_fst.prodMk (measurable_snd.comp measurable_snd)
    exact (h₁ (seen_joint S (P n) (r n))).inter (h₂ (seen_joint S (Q n) (r n)))
  · exact .of_forall fun _ _ _ z hz hd _ he =>
      ⟨⟨z, hz, hd, congrArg Prod.fst he⟩, ⟨z, hz, hd, congrArg Prod.snd he⟩⟩
  filter_upwards [H] with n hn
  intro x hx z hz y hy hy'
  exact hn _ hx _ hz (match_seen hy.1 hy'.1) (match_seen hy.2 hy'.2)

/-- Add the two conditional dimensions on a single measurable patch. The
geometry is required only on the patch. The two conditional and ordinary
mass rates are global almost-everywhere statements. -/
theorem Transverse.dimension (H : Transverse S P Q r s) (hS : MeasurableSet S)
    (hχ : 0 < χ) (hr : HasRate r (-χ)) (hs : HasRate s (-χ))
    (ha : ∀ n, (Q n).space.comap (Q n).read ≤ A.alg)
    (hb : ∀ n, (P n).space.comap (P n).read ≤ B.alg)
    {a b : ℝ} (hp : ∀ᵐ x ∂μ, HasRate (fun n => (P n).mass A.l μ x) a ∧
      HasRate (fun n => μ.real ((P n).cell x)) a)
    (hq : ∀ᵐ x ∂μ, HasRate (fun n => (Q n).mass B.l μ x) b ∧
      HasRate (fun n => μ.real ((Q n).cell x)) b)
    (hd : ∀ᵐ x ∂μ, HasLocalDimension (A.law μ x) x d)
    (he : ∀ᵐ x ∂μ, HasLocalDimension (B.law μ x) x e) :
    ∀ᵐ x ∂μ, x ∈ S → HasLocalDimension μ x (d + e) := by
  have hu := H.half hS hχ hr hs ha hp hd
  have H' : Transverse S Q P r s := H.mono fun _ h => h.swap
  have hv := H'.half hS hχ hr hs hb hq he
  have hP (n : ℕ) : (P n).Coarser (P n) := fun _ _ h => h
  have hQ (n : ℕ) : (Q n).Coarser (Q n) := fun _ _ h => h
  have hj := InvariantGraphs.TwoSided.pair_rate A.meas B.meas hP hQ hb
    (hp.mono fun _ h => h.2) (hp.mono fun _ h => h.1)
    (hq.mono fun _ h => h.2) (hq.mono fun _ h => h.1)
    (hp.mono fun _ h => h.1) (hq.mono fun _ h => h.1)
  refine (H.joint hS).dimension (τ := μ.prod μ) hχ hr hs ?_ ?_
  · filter_upwards [hp, hq, hj] with x hu' hv' h
    have hratio := (hu'.2.mul hv'.2).div h
    rw [sub_self] at hratio
    have hm (n : ℕ) : (μ.prod μ).real ((fun z : X × X => ((P n).read z.1, (Q n).read z.2))
        ⁻¹' {((P n).read x, (Q n).read x)}) =
        μ.real ((P n).cell x) * μ.real ((Q n).cell x) := by
      have heq : (fun z : X × X => ((P n).read z.1, (Q n).read z.2))
          ⁻¹' {((P n).read x, (Q n).read x)} = (P n).cell x ×ˢ (Q n).cell x := by
        ext z
        exact Prod.mk.injEq .. |>.to_iff
      rw [heq, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]
      rfl
    unfold ratio
    simp_rw [hm]
    exact hratio
  · filter_upwards [hu, hv] with x hu' hv' hx
    have hm := (hu' hx).mul (hv' hx)
    rw [add_mul]
    simp_rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]
    exact hm

end InvariantGraphs.TwoSided.Counting
