import TheoremBBridge.NeutralControl
import LedrappierYoung.NeutralTower

/-!
# Closing the entropy endpoint with moving observations

For slope p refine the original symbol by the observation chosen at that
precision. The fixed terminal label only needs to be recovered within
each refined past. The neutral estimate of `NeutralWindow` then costs
at most the neutral rank times p. The finite code of that past may change
with p, since we take the limit only after obtaining a KS entropy bound.
-/

open MeasureTheory Set Filter InvariantGraphs InvariantGraphs.LedrappierYoung
open InvariantGraphs.PartitionBridge SmoothDynamics.Subordinate SmoothDynamics.FastLeaves
open ErgodicTheory.Entropy
open scoped Topology

namespace LedrappierYoung.Recurrent

variable {X I J : Type} [MeasurableSpace X] {μ : Measure X}
    {T : X ≃ X} {a : X → I} {b : X → J} {m n q : ℕ}
    {F L : Label X} {p t f ε : ℝ} {U E : Set X}

omit [MeasurableSpace X] in
private theorem paired_branches (ha : BoundedBranches T a) (hb : BoundedBranches T b) :
    BoundedBranches T (fun x => (a x, b x)) := by
  obtain ⟨N, ha⟩ := ha
  obtain ⟨M, hb⟩ := hb
  refine ⟨N*M, fun i => ?_⟩
  obtain ⟨A, hA, hA'⟩ := ha i.1
  obtain ⟨B, hB, hB'⟩ := hb i.2
  refine ⟨A ×ˢ B, by rw [Finset.card_product]; exact Nat.mul_le_mul hA hB, ?_⟩
  intro x hx
  exact Finset.mem_product.mpr ⟨hA' x (congrArg Prod.fst hx), hB' x (congrArg Prod.snd hx)⟩

private theorem neutral_balance {ε p f A d : ℝ} (hε : 0 < ε)
    (hp : 3 * ε < p) (hf : 2 * ε < f) (hA : 0 ≤ A) (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, ∀ j ≤ n,
      A * scale ε (j+n) * (scale (- -ε) n * scale (-p) n + scale (-f) n) < d := by
  have decay {u : ℝ} (hu : u < 0) : Tendsto (scale u) atTop (𝓝 0) := by
    unfold scale
    simpa only [Real.exp_nat_mul] using tendsto_pow_atTop_nhds_zero_of_lt_one
      (Real.exp_pos u).le (Real.exp_lt_one_iff.mpr hu)
  have h := ((decay (sub_neg.mpr hp)).add (decay (sub_neg.mpr hf))).const_mul A
  rw [add_zero, mul_zero] at h
  filter_upwards [h.eventually_lt_const hd] with n hn j hj
  have hjε := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hε.le
  refine lt_of_le_of_lt ?_ hn
  rw [mul_assoc A, mul_add]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hA <;>
    simp only [scale, Nat.cast_add, ← Real.exp_add, Real.exp_le_exp] <;>
    linarith only [hjε]


variable [IsProbabilityMeasure μ]

private theorem bounded_piece {c : X → ℝ} (hm : Measurable c) {β : ℝ} (hβ : 0 < β) :
    ∃ (K : Set X) (M : ℝ), MeasurableSet K ∧ μ.real Kᶜ < β ∧ 1 ≤ M ∧ ∀ x ∈ K, c x ≤ M := by
  obtain ⟨K, hK, hk, M, h⟩ := uniform_upper_of_ae_bddAbove (μ := μ)
    (f := fun _ => c) (fun _ => hm.aemeasurable)
    (ae_of_all _ fun x => ⟨c x, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩) hβ
  exact ⟨K, max 1 M, hK, hk, le_max_left _ _, fun x hx => (h x hx 0).trans (le_max_right _ _)⟩
variable [MetricSpace X]

private theorem window_of_control
    (hE : ∀ᵐ x ∂μ, x ∈ E) (hs : ∀ x ∈ E, ∀ y ∈ E,
      L.l x = L.l y → y ∈ leaf T t x → F.l x = F.l y)
    (hback : ∀ x y, L.l (T x) = L.l (T y) → L.l x = L.l y)
    (hU : MeasurableSet U) (hu : ∀ᵐ x ∂μ, x ∈ U)
    (hε : 0 < ε) (hp : 3 * ε < p) (hf : 2 * ε < f) (htf : t < f)
    (H : ControlAt T U (fun x y => L.l x = L.l y) m (-ε) ε f) :
    Nonempty (WindowChart μ T L F m p) := by
  obtain ⟨π, B, hm, hb, hB, hB₁, H⟩ := H
  refine ⟨π, hm, hb, E ∩ U, hE.and hu, ?_, ?_⟩
  · intro x hx y hy hl he
    refine hs x hx.1 y hy.1 hl (mem_iff_exp_bound.mpr
      ⟨f, htf, B x, zero_le_one.trans (hB₁ _), Eventually.of_forall fun j => ?_⟩)
    simpa only [he, dist_self, mul_zero, zero_add, scale, mul_comm (-f)] using
      (H x hx.2 y hy.2 hl).upper j
  intro d hd β hβ
  obtain ⟨K, C, hK, hk, hc, hbound⟩ := bounded_piece (μ := μ) hB hβ
  let V := K ∩ U
  have he : Vᶜ =ᵐ[μ] Kᶜ := hu.mono fun x hx => by simp [V, hx]
  have hpair (x : X) (hx : x ∈ V) (y : X) (hy : y ∈ V) (h : L.l x = L.l y) :
      BackwardControl T x y (dist (π x) (π y)) (-ε) ε f C :=
    (H x hx.2 y hy.2 h).weaken (hB₁ x) dist_nonneg (hbound x hx.1) le_rfl le_rfl
  have hc' : 0 < C := zero_lt_one.trans_le hc
  refine ⟨V, hK.inter hU, (measureReal_congr he).trans_lt hk, ?_⟩
  filter_upwards [neutral_balance hε hp hf (show 0 ≤ C * (C+1) by positivity) hd]
    with n hn x hx y hy hπ j hj hx' hy' hl
  have hl' : L.l x = L.l y := by
    clear hx' hy' hj
    induction j with
    | zero => exact hl
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at hl
      exact ih (hback _ _ hl)
  exact ((hpair x hx y hy hl').transport hc (by linarith only [hε,hf]) n (hpair _ hx' _ hy' hl) hπ).trans_lt
    (hn j hj.le)


variable [CompactSpace X] [BorelSpace X] [MeasurableSpace I] [StandardBorelSpace I] [Countable I]

theorem NeutralRefinements.endpoint {h : ℝ} (H : NeutralRefinements μ T t m n)
    (ht : Ergodic T μ) (hi : Ergodic T.symm μ)
    (ha : Measurable a) (hbr : BoundedBranches T a) (hf : ObservationData μ T F h)
    (hE : ∀ᵐ x ∂μ, x ∈ E) (hs : ∀ x ∈ E, ∀ y ∈ E,
      past T a x = past T a y → y ∈ leaf T t x → F.l x = F.l y) :
    (h : EReal) = ksEntropy μ T := by
  refine le_antisymm (PartialEntropy.oneStep_le_ksEntropy F.le hf.inc ht.toMeasurePreserving
    hf.step) ?_
  have hcost (p : ℝ) (hp : 0 < p) : ksEntropy μ T ≤ ((h + p*m : ℝ) : EReal) := by
    obtain ⟨w, ε, f, Z, hw, hbw, hε, hεp, hεf, htf, hZ, hz, hc⟩ := H p hp
    let v (x : X) := (a x, w x)
    have hv : Measurable v := ha.prodMk hw
    let L := pastLabel T hi.measurable hv
    have hback (x y : X) (he : past T v (T x) = past T v (T y)) : past T v x = past T v y := by
      funext j
      simpa only [past_succ] using congrFun he (j+1)
    have hsep (x : X) (hx : x ∈ E) (y : X) (hy : y ∈ E) (he : past T v x = past T v y) :=
      hs x hx y hy (funext fun j => congrArg Prod.fst (congrFun he j))
    have hv' : ControlAt T Z (fun x y => L.l x = L.l y) m (-ε) ε f := by
      obtain ⟨π, B, hm, hb, hB, hB₁, hc⟩ := hc
      refine ⟨π, B, hm, hb, hB, hB₁, fun x hx y hy he => hc x hx y hy ?_⟩
      change past T v x = past T v y at he
      exact funext fun j => congrArg Prod.snd (congrFun he j)
    obtain ⟨G⟩ := window_of_control (L := L) hE hsep hback hZ hz hε hεp hεf htf hv'
    obtain ⟨B, _, _, V, hV, hvf, hr⟩ :=
      (paired_branches hbr hbw).finite_past ht.measurable hi hv
    exact (G.resolves ht hp).ksEntropy_le ht.toMeasurePreserving hi.measurable hf G.measurable
      G.full G.separates B hV hvf (fun x hx y _ => hr x hx y)
  have hlim : Tendsto (fun p : ℝ => ((h + p*m : ℝ) : EReal)) (𝓝[>] 0) (𝓝 (h : EReal)) := by
    have hcont : Continuous (fun p : ℝ => ((h + p*m : ℝ) : EReal)) :=
      EReal.continuous_coe_iff.mpr (by fun_prop)
    simpa using (hcont.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with p hp
  exact hcost p hp


section Tower

variable {τ χ : ℕ → ℝ} {L : ℕ → Label X} {rank : ℕ → ℕ}

theorem Tower.formula_of_refinements (H : Tower μ T a U q τ χ E L)
    (ht : Ergodic T μ) (ha : Measurable a) (hbr : BoundedBranches T a) (hq : 1 ≤ q)
    (hn : NeutralRefinements μ T (τ q) m n)
    (hmesh : HasMesh X) (hg : MixedCoordinates μ T a U q τ χ rank) :
    ∃ δ, FlagFormula μ T L q χ δ ∧
      ∀ i, i < q → δ (i+1) - δ i ≤ (rank (i+1) : ℝ) := by
  let f : X ≃ᵐ X := ⟨T, ht.measurable, GeometricBound.inverse_measurable ht.measurable⟩
  have hi : Ergodic T.symm μ := Ergodic.symm (e := f) ht
  obtain ⟨P, hp⟩ := H.common ht.measurable ha hbr
  have ho : ObservationData μ T (L q) (PartialEntropy.value (L q).alg μ T) := by
    obtain ⟨V, hV, hv, hinj⟩ := H.generates ht q hq le_rfl
    refine ⟨?_, generating_of_injOn ht.measurable (L q).meas hV hv hinj, ?_⟩
    · rw [(hp q le_rfl).refinement ht.measurable]
      exact le_sup_right
    · rw [(hp q le_rfl).entropy ht.measurable]
      exact (hp q le_rfl).oneStep ht.measurable
  have hend := hn.endpoint ht hi ha hbr ho H.full (fun x hx y hy h h' =>
    ((H.codes q hq le_rfl).on_core _ hx _ hy).mpr ⟨h,h'⟩)
  exact complete_flag_of_windows ht hq H.zero hend (H.generates ht) H.nested hp
    (fun _ hi => H.positive _ (Nat.succ_pos _) hi)
    (fun _ hi => (H.shrinks ht _ (Nat.succ_pos _) hi).onPieces) (H.windows ht hg hp) hmesh


end Tower

end LedrappierYoung.Recurrent
