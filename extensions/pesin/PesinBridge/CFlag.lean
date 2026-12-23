import PesinBridge.TubeLocal
import PesinBridge.TubeDistance

/-!
# Crossing a base exponent in a gap in the vertical spectrum

Inside a larger fast plaque, the smaller fast plaque can be recognized
by requiring that its projection lie in the corresponding smaller base
plaque. This is a local assertion and requires no global embeddedness.
-/
open Filter Topology Set Bundle Manifold Module
open scoped ContDiff Manifold NNReal
open SmoothDynamics SmoothDynamics.Pesin SmoothDynamics.Frame SmoothDynamics.QuotientFlags
open RenormalisationCLT.Pesin

namespace InvariantGraphs

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "R(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

section Linear

variable {U V : Type} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]

/-- A tangent vector on the wide flag whose projection is on the narrow
flag is already on the narrow flag if the intervening bands are horizontal. -/
theorem vertical_gap_band {X : ℝ → Submodule ℝ U} {Y : ℝ → Submodule ℝ V}
    {p : U →ₗ[ℝ] V} (hi : iSupIndep Y) (hm : ∀ i, (X i).map p = Y i)
    {s t : ℝ} (hst : s ≤ t) (hg : ∀ i ∈ Ioc s t, X i ⊓ LinearMap.ker p = ⊥)
    {v : U} (hv : v ∈ band X (Ioi s)) (hp : p v ∈ band Y (Ioi t)) :
    v ∈ band X (Ioi t) := by
  rw [← map_band hm] at hp
  obtain ⟨w, hw, he⟩ := hp
  have hsub : band X (Ioi t) ≤ band X (Ioi s) := band_mono X (Ioi_subset_Ioi hst)
  have h : v - w ∈ band X (Ioi s) ⊓ LinearMap.ker p :=
    ⟨Submodule.sub_mem _ hv (hsub hw), LinearMap.mem_ker.mpr (by rw [map_sub, he, sub_self])⟩
  rw [band_inf_ker hi hm] at h
  have hl : band (fun i => X i ⊓ LinearMap.ker p) (Ioi s) ≤ band X (Ioi t) := by
    refine iSup₂_le fun i his => ?_
    rcases le_or_gt i t with hit | hit
    · dsimp only
      rw [hg i ⟨his,hit⟩]
      exact bot_le
    · exact inf_le_left.trans (le_iSup₂ (f := fun j (_ : j ∈ Ioi t) => X j) i hit)
  simpa using Submodule.add_mem _ (hl h) hw

end Linear

section Calculus
variable {U V W Z : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

private theorem local_injection [FiniteDimensional ℝ W] {g : U → W} {D : U →L[ℝ] W}
    (h : HasStrictFDerivAt g D 0) (hi : ∀ v, D v = 0 → v = 0) :
    ∃ S ∈ 𝓝 (0 : U), InjOn g S := by
  obtain ⟨l, hl⟩ := D.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.mpr hi)
  let L := l.toContinuousLinearMap
  have H := L.hasStrictFDerivAt.comp (0 : U) h
  have he : L.comp D = (ContinuousLinearEquiv.refl ℝ U : U →L[ℝ] U) :=
    ContinuousLinearMap.ext fun u => DFunLike.congr_fun hl u
  rw [he] at H
  let e := H.toOpenPartialHomeomorph (L ∘ g)
  exact ⟨e.source, e.open_source.mem_nhds H.mem_toOpenPartialHomeomorph_source,
    fun _ hu _ hv heq => e.injOn hu hv (congrArg L heq)⟩

private theorem local_flag_test [FiniteDimensional ℝ W] [FiniteDimensional ℝ Z]
    {g : U → W} {p : U → Z} {q : V → Z}
    (hg : ContDiffAt ℝ 1 g 0) (hp : ContDiffAt ℝ 1 p 0) (hq : ContDiffAt ℝ 1 q 0)
    (hi : ∀ u v, fderiv ℝ g 0 u = 0 → fderiv ℝ p 0 u = fderiv ℝ q 0 v → u = 0 ∧ v = 0) :
    ∃ S ∈ 𝓝 (0 : U × V), InjOn (fun w : U × V => (g w.1, p w.1 - q w.2)) S := by
  have hd {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → Y} (h : ContDiffAt ℝ 1 f 0) :=
    h.hasStrictFDerivAt (h.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero
  have h₁ := (ContinuousLinearMap.fst ℝ U V).hasStrictFDerivAt (x := (0 : U × V))
  have h₂ := (ContinuousLinearMap.snd ℝ U V).hasStrictFDerivAt (x := (0 : U × V))
  refine local_injection (((hd hg).comp (0 : U × V) h₁).prodMk
    (((hd hp).comp (0 : U × V) h₁).sub ((hd hq).comp (0 : U × V) h₂))) ?_
  rintro ⟨u,v⟩ huv
  exact Prod.ext (hi u v (congrArg Prod.fst huv)
    (sub_eq_zero.mp (congrArg Prod.snd huv))).1 (hi u v (congrArg Prod.fst huv)
    (sub_eq_zero.mp (congrArg Prod.snd huv))).2

end Calculus
variable {d k : ℕ} {N M : Type}
  [MetricSpace N] [ChartedSpace E(d) N] [MetricSpace M] [ChartedSpace E(k) M]
  [IsManifold I(d) ∞ N] [IsManifold I(k) ∞ M]
  [RiemannianBundle R(d,N)] [RiemannianBundle R(k,M)]
  {α β : ℝ} {proj : N → M} {φ : M → N}
variable {s t : ℝ} {F : N ≃ N} {f : M ≃ M}
  {P Q : ImmersedLeaf I(d) N β} {L : ImmersedLeaf I(k) M α}
  {x : M} {z : N}

omit [IsManifold I(d) ∞ N] [RiemannianBundle R(d,N)] in
private theorem local_readout {e : N → E(Q.dim)}
    (h : LeafControl F t Q.param e) :
    ∀ᶠ u in 𝓝 0, e (Q.param u) = u := by
  obtain ⟨D,_,hD,_,hi⟩ := h.inverse
  filter_upwards [tube_preimage_mem_of_leafControl h (half_pos hD)] with u hu
  exact Q.injective (hi _ (fun i => (hu i).trans_lt
    (mul_lt_mul_of_pos_right (half_lt_self hD) (Real.exp_pos _)))).1

omit [IsManifold I(d) ∞ N] [RiemannianBundle R(d,N)] in
private theorem readout_injective {e : N → E(Q.dim)}
    (h : LeafControl F t Q.param e) (he : ContMDiffAt I(d) I(Q.dim) ∞ e (Q.param 0))
    {v : TangentSpace I(d) (Q.param 0)}
    (hv : v ∈ range (mfderiv I(Q.dim) I(d) Q.param 0))
    (hz : mfderiv I(d) I(Q.dim) e (Q.param 0) v = 0) : v = 0 := by
  obtain ⟨w,rfl⟩ := hv
  have heq : e ∘ Q.param =ᶠ[𝓝 0] id := local_readout h
  have h₁ := mfderiv_comp_apply 0 (he.mdifferentiableAt (by simp))
    (Q.holder.1.mdifferentiable one_ne_zero 0) w
  rw [heq.mfderiv_eq, mfderiv_id, hz] at h₁
  change w = 0 at h₁
  rw [h₁, map_zero]

omit [IsManifold I(d) ∞ N] [RiemannianBundle R(d,N)] [RiemannianBundle R(k,M)] in
set_option maxHeartbeats 1650000 in
private theorem flag_test {e : N → E(Q.dim)}
    (hQ : LeafControl F t Q.param e)
    (he : ContMDiffAt I(d) I(Q.dim) ∞ e (Q.param 0))
    (hP : P.param 0 = Q.param 0)
    (hL : L.param 0 = proj (P.param 0))
    (hp : ContMDiff I(d) I(k) 1 proj)
    (htr : ∀ v ∈ range (mfderiv I(P.dim) I(d) P.param 0),
      mfderiv I(d) I(k) proj (P.param 0) v ∈ range (mfderiv I(L.dim) I(k) L.param 0) →
        v ∈ range (mfderiv I(Q.dim) I(d) Q.param 0)) :
    ∃ S ∈ 𝓝 (0 : E(P.dim) × E(L.dim)), ∀ u v u' v', (u,v) ∈ S → (u',v') ∈ S →
      proj (P.param u) = L.param v → proj (P.param u') = L.param v' →
      e (P.param u) = e (P.param u') → u = u' := by
  let b := extChartAt I(k) (L.param 0)
  have hb : ContMDiffAt I(k) I(k) 1 b (L.param 0) := contMDiffAt_extChartAt
  have hb' : ContMDiffAt I(k) I(k) 1 b ((proj ∘ P.param) 0) := by
    rwa [Function.comp_apply, ← hL]
  have he' : ContMDiffAt I(d) I(Q.dim) 1 e (P.param 0) := by
    rw [hP]
    exact he.of_le (by simp)
  have hg := contMDiffAt_iff_contDiffAt.mp (he'.comp 0 (P.holder.1 0))
  have hpp := hp.comp P.holder.1
  have h₁ := contMDiffAt_iff_contDiffAt.mp (hb'.comp 0 (hpp 0))
  have h₂ := contMDiffAt_iff_contDiffAt.mp (hb.comp 0 (L.holder.1 0))
  have hi : ∀ u v, fderiv ℝ (e ∘ P.param) 0 u = 0 →
      fderiv ℝ (b ∘ proj ∘ P.param) 0 u = fderiv ℝ (b ∘ L.param) 0 v → u = 0 ∧ v = 0 := by
    intro u v hu hv
    have hx := mfderiv_comp_apply 0 (he'.mdifferentiableAt one_ne_zero)
      (P.holder.1.mdifferentiable one_ne_zero 0) u
    have h₃ := mfderiv_comp_apply 0 (hb'.mdifferentiableAt one_ne_zero)
      (hpp.mdifferentiable one_ne_zero 0) u
    have h₄ := mfderiv_comp_apply 0 (hb.mdifferentiableAt one_ne_zero)
      (L.holder.1.mdifferentiable one_ne_zero 0) v
    rw [mfderiv_eq_fderiv] at hx h₃ h₄
    have hh := mfderiv_congr_point (I := I(d)) (I' := I(Q.dim)) (f := e) hP
    have hh' : mfderiv I(d) I(Q.dim) e (Q.param 0)
        (mfderiv I(P.dim) I(d) P.param 0 u) = 0 :=
      (congrArg (fun A : E(d) →L[ℝ] E(Q.dim) => A
        (mfderiv I(P.dim) I(d) P.param 0 u)) hh.symm).trans (hx.symm.trans hu)
    have h₅ := mfderiv_comp_apply 0 (hp.mdifferentiable one_ne_zero (P.param 0))
      (P.holder.1.mdifferentiable one_ne_zero 0) u
    have h₆ := mfderiv_congr_point (I := I(k)) (I' := I(k)) (f := b) hL
    have heq : mfderiv I(d) I(k) proj (P.param 0) (mfderiv I(P.dim) I(d) P.param 0 u) =
        mfderiv I(L.dim) I(k) L.param 0 v := by
      refine h₅.symm.trans ?_
      have h₇ := congrArg (fun D : E(k) →L[ℝ] E(k) =>
        D (mfderiv I(P.dim) I(k) (proj ∘ P.param) 0 u)) h₆
      have hh₇ := h₇.trans (h₃.symm.trans (hv.trans h₄))
      dsimp only [b] at hh₇
      rw [mfderiv_extChartAt_self] at hh₇
      exact hh₇
    have hmem := htr _ (mem_range_self u) ⟨v,heq.symm⟩
    have hz := readout_injective hQ he hmem hh'
    have hu0 : u = 0 := P.immersion 0 (hz.trans (map_zero _).symm)
    have hz' : mfderiv I(P.dim) I(d) P.param 0 u = 0 := hz
    have hzero := (congrArg (mfderiv I(d) I(k) proj (P.param 0)) hz').trans (map_zero _)
    exact ⟨hu0, L.immersion 0 (heq.symm.trans (hzero.trans (map_zero _).symm))⟩
  obtain ⟨S,hS,hj⟩ := local_flag_test hg h₁ h₂ hi
  refine ⟨S,hS, fun u v u' v' h h' hv hv' heq => congrArg Prod.fst (hj h h' ?_)⟩
  simp only [Function.comp_apply, hv, hv', sub_self, heq]
theorem tube_of_faster {X : Type*} [MetricSpace X] {T : X ≃ X} {r : ℝ}
    {w : X} (hst : s ≤ t) (hr : 0 ≤ r) : Tube T t r w ⊆ Tube T s r w :=
  fun _ hy i => (hy i).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hst) (Nat.cast_nonneg _))) hr)

omit [IsManifold I(d) ∞ N] [RiemannianBundle R(d,N)] in
private theorem param_in_tube {U : Type*} [NormedAddCommGroup U] {p : U → N} {e : N → U}
    (h : LeafControl F s p e) {S : Set U} (hS : S ∈ 𝓝 0) :
    ∃ R > (0 : ℝ), Tube F s R (p 0) ⊆ p '' S := by
  obtain ⟨r,hr,hsub⟩ := tube_subset_image_of_leafControl h hS
  exact ⟨_, half_pos hr, hsub _ (half_pos hr) (half_lt_self hr)⟩

set_option maxHeartbeats 1800000 in
/-- Local pullback of the narrow disk inside the wide disk. Constants
are chosen after the point and are uniform on the indicated tubes. -/
theorem pullback_fast_tube (hP : FastDisk I(d) F s z P) (hQ : FastDisk I(d) F t z Q)
    (hL : FastDisk I(k) f t x L) (hx : proj z = x)
    (hp : ContMDiff I(d) I(k) 1 proj) (hfac : Function.Semiconj proj F f)
    {K : ℝ≥0} (hK : LipschitzWith K proj) (hst : s ≤ t)
    (htr : ∀ v ∈ range (mfderiv I(P.dim) I(d) P.param 0),
      mfderiv I(d) I(k) proj z v ∈ range (mfderiv I(L.dim) I(k) L.param 0) →
        v ∈ range (mfderiv I(Q.dim) I(d) Q.param 0))
    {R : ℝ} (hR : 0 < R) :
    ∃ δ > (0 : ℝ), ∀ y ∈ Tube F s δ z, proj y ∈ Tube f t δ x → y ∈ Tube F t R z := by
  obtain ⟨_,hp₀,_⟩ := hP.control
  obtain ⟨e,hq,he⟩ := hQ.control
  obtain ⟨_,hl,_⟩ := hL.control
  have hc : P.param 0 = z := hP.center
  have hc' : Q.param 0 = z := hQ.center
  have hl' : L.param 0 = x := hL.center
  obtain ⟨S,hS,hj⟩ := flag_test (P := P) (Q := Q) (L := L) hq (by rwa [hc'])
    (hc.trans hc'.symm) (by rw [hc,hx,hl']) hp (by rwa [hc])
  rw [← Prod.mk_zero_zero, nhds_prod_eq] at hS
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_prod_iff.mp hS
  obtain ⟨r,hr,hu⟩ := param_in_tube hp₀ hU
  obtain ⟨l,hlt,hv⟩ := param_in_tube hl hV
  rw [hc] at hu
  rw [hl'] at hv
  have hb : Function.Semiconj proj F.symm f.symm := fun w =>
    f.injective (by rw [← hfac.eq, F.apply_symm_apply, f.apply_symm_apply])
  obtain ⟨m,hm,hm'⟩ := exists_between (lt_min hr (lt_min hR
    (div_pos hlt (by positivity : (0 : ℝ) < (K : ℝ) + 1))))
  obtain ⟨hmr,hmR,hmk⟩ := (show m < r ∧ m < R ∧ m < l / ((K : ℝ) + 1) by
    simpa only [lt_min_iff] using hm')
  have hkm : (K : ℝ) * m ≤ l := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < (K : ℝ) + 1)).mp hmk
    linarith
  have hq0 : e z = 0 := by rw [← hc']; exact (local_readout hq).self_of_nhds
  have hnear : ∀ᶠ w in 𝓝 z, Q.param (e w) ∈ Tube F t m z ∧ e (Q.param (e w)) = e w := by
    have ht : Tendsto e (𝓝 z) (𝓝 0) := hq0 ▸ he.continuousAt.tendsto
    refine ht.eventually (p := fun u => Q.param u ∈ Tube F t m z ∧ e (Q.param u) = u) ?_
    have hh := tube_preimage_mem_of_leafControl hq hm
    rw [hc'] at hh
    exact (eventually_mem_set.mpr hh).and (local_readout hq)
  obtain ⟨δ,hδ,hδ'⟩ := Metric.eventually_nhds_iff.mp hnear
  refine ⟨min (δ/2) (min r l), by positivity, fun y hy hy' => ?_⟩
  have hdy : dist z y ≤ min (δ/2) (min r l) := by simpa using hy 0
  obtain ⟨hqm, heq⟩ := hδ' (y := y) (by
    rw [dist_comm]; exact (hdy.trans (min_le_left _ _)).trans_lt (half_lt_self hδ))
  have hpr : proj (Q.param (e y)) ∈ Tube f t l x := by
    intro i
    rw [← hx, ← hb.iterate_right, ← hb.iterate_right]
    refine (hK.dist_le_mul _ _).trans ((mul_le_mul_of_nonneg_left (hqm i) K.2).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hkm (Real.exp_pos _).le
  obtain ⟨u,hu₁,huy⟩ := hu (tube_mono ((min_le_right _ _).trans (min_le_left _ _)) hy)
  obtain ⟨v,hv₁,hvy⟩ := hv (tube_mono ((min_le_right _ _).trans (min_le_right _ _)) hy')
  obtain ⟨u',hu₂,huq⟩ := hu (tube_mono hmr.le (tube_of_faster hst hm.le hqm))
  obtain ⟨v',hv₂,hvq⟩ := hv hpr
  have he' := hj u v u' v' (hUV ⟨hu₁,hv₁⟩) (hUV ⟨hu₂,hv₂⟩)
    (by rw [huy,hvy]) (by rw [huq,hvq]) (by rw [huy,huq,heq])
  have hyy := (huy.symm.trans (congrArg P.param he')).trans huq
  rw [hyy]
  exact tube_mono hmR.le hqm

end InvariantGraphs
