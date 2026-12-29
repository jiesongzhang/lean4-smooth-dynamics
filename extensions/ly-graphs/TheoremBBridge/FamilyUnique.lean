import TheoremBBridge.FamilyFast
import TheoremBBridge.ExampleFiber

/-!
# Uniqueness over the full fast leaf of a Fourier example

Fast partners eventually enter one compact affine patch in negative
time. Projective points at infinity are thus excluded. On a common
fiber the forward amplification in that patch is at most the n-th
power of the larger multiplier.
-/

open Set Filter Topology Real
open scoped LedrappierYoung.CatModel
open InvariantGraphs InvariantGraphs.ExampleCat InvariantGraphs.ExampleProjective
open InvariantGraphs.ExampleVertical

namespace LedrappierYoung.Fourier
noncomputable section

variable (d : Data) {a b τ : ℝ}

theorem past_projection (ha : 1 < a) (hb : 1 < b) (i : Bool)
    (n : ℕ) (z : X × Plane) :
    ((extension d ha hb i).symm^[n] z).1 = (base d.A).symm^[n] z.1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',← ih]
    rfl

theorem project_fast (ha : 1 < a) (hb : 1 < b) (i : Bool)
    {x : X} {z : X × Plane}
    (hz : z ∈ FastLeaf (extension d ha hb i).toEquiv τ (lift d i (if i then b else a) x)) :
    z.1 ∈ FastLeaf (base d.A).toEquiv τ x := by
  obtain ⟨s,hs,C,hC,hz⟩ := hz
  refine ⟨s,hs,C,hC,?_⟩
  filter_upwards [hz] with n hn
  let F := extension d ha hb i
  change dist (F.symm^[n] (lift d i (if i then b else a) x)) (F.symm^[n] z) ≤ _ at hn
  rw [Prod.dist_eq,past_projection,past_projection] at hn
  exact le_of_max_le_left hn

theorem chart_tail (ha : 1 < a) (hb : 1 < b) (i : Bool) (hτ : 0 ≤ τ) :
    let F := extension d ha hb i
    let g := lift d i (if i then b else a)
    ∃ K : Set V, IsCompact K ∧ ∀ x : X, ∀ z ∈ FastLeaf F.toEquiv τ (g x),
      ∀ᶠ n : ℕ in atTop, (F.symm^[n] z).2 ∈ embed '' K := by
  let c := if i then b else a
  have hc : 1 < c := by cases i; exact ha; exact hb
  let S := range (fun x => axis i (value d c x))
  have hS : IsCompact S := isCompact_range ((continuous_axis i).comp (continuous_value d hc))
  obtain ⟨δ,hδ,hδ'⟩ := (hS.image continuous_embed).exists_cthickening_subset_open
    openEmbedding_embed.isOpen_range (image_subset_range _ _)
  let R := Metric.cthickening δ (embed '' S)
  have hr : IsCompact R := Metric.isClosed_cthickening.isCompact
  refine ⟨coords '' R,hr.image_of_continuousOn (continuousOn_coords.mono hδ'),?_⟩
  intro x z hz
  filter_upwards [CatModel.fast_small hτ hz hδ] with n hn
  let F := extension d ha hb i
  change dist (F.symm^[n] z) (F.symm^[n] (lift d i c x)) ≤ δ at hn
  rw [past (d := d) (invariant_lift d ha hb i),Prod.dist_eq] at hn
  have hg (y : X) : (lift d i c y).2 ∈ embed '' S := ⟨_,mem_range_self y,rfl⟩
  have hm : (F.symm^[n] z).2 ∈ R := Metric.mem_cthickening_of_dist_le _ _ _ _
    (hg _) (le_of_max_le_right hn)
  refine ⟨_,mem_image_of_mem coords hm,?_⟩
  obtain ⟨v,hv⟩ := hδ' hm
  rw [← hv,coords_embed]

private theorem fiber_iterate_bound (ha : 1 < a) (hab : a < b)
    (p : ℕ → V) (v w : V) (n : ℕ) :
    dist (iterate a b p n v) (iterate a b p n w) ≤ b^n * dist v w := by
  have hp := (zero_lt_one.trans ha).le
  have hq := hp.trans hab.le
  have step_bound (u v w : V) : dist (step a b u v) (step a b u w) ≤ b * dist v w := by
    simp only [Prod.dist_eq,step,Real.dist_eq,add_sub_add_right_eq_sub,← mul_sub,
      abs_mul,abs_of_nonneg hp,abs_of_nonneg hq]
    exact max_le (mul_le_mul hab.le (le_max_left _ _) (abs_nonneg _) hq)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hq)
  induction n with
  | zero => simp [iterate]
  | succ n ih =>
    simp only [iterate,Function.comp_apply,pow_succ',mul_assoc]
    exact (step_bound _ _ _).trans (mul_le_mul_of_nonneg_left ih hq)

private theorem affine_bound (ha : 1 < a) (hab : a < b) (i : Bool)
    {z w : X × Plane} {K : Set V}
    (hzw : z.1 = w.1) (hz : z.2 ∈ embed '' K) (hw : w.2 ∈ embed '' K) (n : ℕ) :
    let G := (extension d ha (ha.trans hab) i)^[n]
    (G z).2 ∈ range embed ∧ (G w).2 ∈ range embed ∧
    dist (coords (G z).2) (coords (G w).2) ≤ b^n * dist (coords z.2) (coords w.2) := by
  obtain ⟨x,v⟩ := z
  obtain ⟨y,u⟩ := w
  change x = y at hzw
  subst y
  obtain ⟨s,_,hs⟩ := hz
  obtain ⟨t,_,ht⟩ := hw
  change embed s = v at hs
  change embed t = u at ht
  subst v u
  simp only [extension,skew_iterate_embed,coords_embed]
  exact ⟨mem_range_self _,mem_range_self _,fiber_iterate_bound ha hab _ _ _ _⟩

private theorem pullback_bound (ha : 1 < a) (hab : a < b) (i : Bool)
    {z w : X × Plane} {K : Set V} (hzw : z.1 = w.1) (n : ℕ)
    (hz : ((extension d ha (ha.trans hab) i).symm^[n] z).2 ∈ embed '' K)
    (hw : ((extension d ha (ha.trans hab) i).symm^[n] w).2 ∈ embed '' K) :
    let F := extension d ha (ha.trans hab) i
    z.2 ∈ range embed ∧ w.2 ∈ range embed ∧
      dist (coords z.2) (coords w.2) ≤ b^n *
        dist (coords (F.symm^[n] z).2) (coords (F.symm^[n] w).2) := by
  let F := extension d ha (ha.trans hab) i
  have hn (q : X × Plane) : F^[n] (F.symm^[n] q) = q :=
    (Function.LeftInverse.iterate F.apply_symm_apply n) q
  have hpast : (F.symm^[n] z).1 = (F.symm^[n] w).1 := by
    rw [past_projection,past_projection,hzw]
  have hu := affine_bound d ha hab i hpast hz hw n
  change (F^[n] (F.symm^[n] z)).2 ∈ _ ∧ (F^[n] (F.symm^[n] w)).2 ∈ _ ∧
    dist (coords (F^[n] (F.symm^[n] z)).2) (coords (F^[n] (F.symm^[n] w)).2) ≤ _ at hu
  rwa [hn,hn] at hu

/-- The endpoint is allowed since every fast orbit has strictly faster decay. -/
theorem unique_projection (ha : 1 < a) (hab : a < b) (i : Bool)
    (hτ : log b ≤ τ) (x : X) :
    InjOn Prod.fst (FastLeaf (extension d ha (ha.trans hab) i).toEquiv τ
      (lift d i (if i then b else a) x)) := by
  let F := extension d ha (ha.trans hab) i
  let g := lift d i (if i then b else a)
  have hp := zero_lt_one.trans (ha.trans hab)
  obtain ⟨K,hK,hg⟩ := chart_tail d ha (ha.trans hab) i ((log_pos (ha.trans hab)).le.trans hτ)
  obtain ⟨B,hB,hp'⟩ := CatModel.compact_patch hK
  have hB' := zero_le_one.trans hB
  intro z hz w hw hzw
  have ht := ((CatModel.scale_fast hp hτ hz).add (CatModel.scale_fast hp hτ hw)).const_mul B
  rw [add_zero,mul_zero] at ht
  have both := (hg x z hz).and (hg x w hw)
  have hd : dist (coords z.2) (coords w.2) ≤ 0 := by
    apply ge_of_tendsto ht
    filter_upwards [both] with n hn
    refine (pullback_bound d ha hab i hzw n hn.1 hn.2).2.2.trans
      ((mul_le_mul_of_nonneg_left (hp' _ hn.1 _ hn.2).1 (pow_pos hp n).le).trans ?_)
    have htri := dist_triangle (F.symm^[n] z) (F.symm^[n] (g x)) (F.symm^[n] w)
    rw [dist_comm (F.symm^[n] z) (F.symm^[n] (g x))] at htri
    rw [Prod.dist_eq] at htri
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (le_of_max_le_right htri) hB') (pow_pos hp n).le).trans_eq ?_
    rw [mul_left_comm (b^n) B,mul_add (b^n)]
    rfl
  obtain ⟨n,hn⟩ := both.exists
  obtain ⟨⟨v,hv⟩,⟨u,hu⟩,_⟩ := pullback_bound d ha hab i hzw n hn.1 hn.2
  apply Prod.ext hzw
  rw [← hv,← hu] at hd ⊢
  rw [coords_embed,coords_embed] at hd
  exact congrArg embed (dist_le_zero.mp hd)

end
end LedrappierYoung.Fourier
