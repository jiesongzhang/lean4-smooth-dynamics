/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarseMarking
public import SmoothDynamics.RankOne.ImmersionBounds
public import SmoothDynamics.RankOne.Stabilizer
import Mathlib.Tactic.Positivity

/-!
# Comparing chords using the logarithmic product

On a bounded set of linear parameters the logarithm of the relative
group displacement is comparable to their difference. Translate a
short pair back to its first point. On the remaining compact set,
injectivity makes both denominators in the Hölder ratios positive.
No smooth structure on the homogeneous space enters the argument.
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped ContDiff

namespace SmoothDynamics.RankOne.Coarse

variable {G U Z : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

private theorem product_lip {f : U × U → U} (hf : ContDiff ℝ ∞ f) (s : ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ x u v : U, ‖x‖ ≤ s → ‖u‖ ≤ s → ‖v‖ ≤ s →
      ‖f (x, u) - f (x, v)‖ ≤ L * ‖u - v‖ := by
  let := FiniteDimensional.proper ℝ U
  obtain ⟨C, hc⟩ := (isCompact_closedBall (0 : U × U) s).exists_bound_of_continuousOn
    (hf.continuous_fderiv (by simp)).continuousOn
  refine ⟨|C| + 1, by positivity, fun x u v hx hu hv ↦ ?_⟩
  have h (z : U) (hz : ‖z‖ ≤ s) : (x, z) ∈ closedBall (0 : U × U) s := by
    rw [mem_closedBall, dist_zero_right, Prod.norm_def]
    exact max_le hx hz
  have hi := (convex_closedBall (0 : U × U) s).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ hf.differentiable (by simp) z)
    (fun z hz ↦ (hc z hz).trans ((le_abs_self C).trans
      (le_add_of_nonneg_right zero_le_one))) (h _ hv) (h _ hu)
  have he : ‖(x, u) - (x, v)‖ = ‖u - v‖ := by
    rw [Prod.norm_def]
    change max ‖x - x‖ ‖u - v‖ = _
    rw [sub_self, norm_zero, max_eq_right (norm_nonneg _)]
  rwa [he] at hi

/-- Estimate the logarithm of a quotient in both directions over an
arbitrary bounded parameter disk. -/
theorem log_product_chord (expY : U ≃ₜ G) (h₀ : expY 0 = 1)
    (hinv : ∀ v, expY (-v) = (expY v)⁻¹)
    (hm : ContDiff ℝ ∞ (fun p : U × U ↦ expY.symm (expY p.1 * expY p.2)))
    {i : Z →L[ℝ] U} (hi : Injective i) {r : ℝ} (hr : 0 < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ u : Z, ‖u‖ ≤ r → ∀ v : Z, ‖v‖ ≤ r →
      let d := expY.symm ((expY (i u))⁻¹ * expY (i v))
      ‖d‖ ≤ K * ‖u - v‖ ∧ ‖u - v‖ ≤ K * ‖d‖ := by
  let s := ‖i‖ * r
  have hsz (z : Z) (hz : ‖z‖ ≤ r) : ‖i z‖ ≤ s :=
    (i.le_opNorm z).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg _))
  obtain ⟨A, ha, hA⟩ := product_lip hm s
  obtain ⟨B, hb, hB⟩ := product_lip hm (max s (A * (s + s)))
  obtain ⟨C, hc, hC⟩ := lower_constant hi
  let D := max (A * ‖i‖) (C * B)
  refine ⟨D, lt_max_of_lt_right (mul_pos hc hb), fun u hu v hv ↦ ?_⟩
  let d := expY.symm ((expY (i u))⁻¹ * expY (i v))
  have hz : expY.symm 1 = 0 := expY.injective (by rw [expY.apply_symm_apply, h₀])
  have hd : ‖d‖ ≤ A * ‖i u - i v‖ := by
    have h := hA (-i u) (i u) (i v) (by rw [norm_neg]; exact hsz _ hu) (hsz _ hu) (hsz _ hv)
    simp only [hinv, inv_mul_cancel, hz, zero_sub, norm_neg] at h
    exact h
  have hd' : ‖d‖ ≤ max s (A * (s + s)) :=
    le_max_of_le_right (hd.trans (mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (add_le_add (hsz _ hu) (hsz _ hv))) ha.le))
  have h₁ : ‖i u - i v‖ ≤ B * ‖d‖ := by
    have h := hB (i u) 0 d (le_max_of_le_left (hsz _ hu))
      (by rw [norm_zero]; exact le_max_of_le_left (by unfold s; positivity)) hd'
    simp only [d, h₀, mul_one, expY.symm_apply_apply, expY.apply_symm_apply,
      mul_inv_cancel_left, zero_sub, norm_neg] at h
    exact h
  constructor
  · rw [← map_sub] at hd
    apply (hd.trans (mul_le_mul_of_nonneg_left (i.le_opNorm _) ha.le)).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  · have h := hC (u - v)
    rw [map_sub] at h
    apply (h.trans (mul_le_mul_of_nonneg_left h₁ hc.le)).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

private theorem holder_over_compact {Y : Type*} [TopologicalSpace Y] {s : Set Y}
    (hs : IsCompact s) {a b d : Y → ℝ} (ha : Continuous a) (hb : Continuous b)
    (hd : Continuous d) (hb₀ : ∀ p, 0 ≤ b p) {t δ C : ℝ} (ht : 0 < t) (hc : 0 < C)
    (hpos : ∀ p ∈ s, δ ≤ d p → 0 < b p)
    (h : ∀ p ∈ s, d p ≤ δ → a p ≤ C * b p ^ t) :
    ∃ L : ℝ, 0 < L ∧ ∀ p ∈ s, a p ≤ L * b p ^ t := by
  let T := s ∩ {p | δ ≤ d p}
  have hk : IsCompact T := hs.inter_right (isClosed_le continuous_const hd)
  have hp : Continuous (fun p ↦ b p ^ t) := hb.rpow_const (fun _ ↦ Or.inr ht.le)
  have hn (p : Y) (h : p ∈ T) : 0 < b p ^ t :=
    Real.rpow_pos_of_pos (hpos p h.1 h.2) _
  obtain ⟨D, hD⟩ := hk.exists_bound_of_continuousOn
    (ha.continuousOn.div hp.continuousOn (fun p h ↦ (hn p h).ne'))
  refine ⟨max C D, lt_max_of_lt_left hc, fun p hps ↦ ?_⟩
  rcases le_total (d p) δ with hu | hu
  · exact (h p hps hu).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (hb₀ _) _))
  · have hm : p ∈ T := ⟨hps, hu⟩
    apply (div_le_iff₀ (hn p hm)).mp
    have he := hD p hm
    rw [Real.norm_eq_abs] at he
    exact le_max_of_le_right ((le_abs_self _).trans he)

variable {X W : Type*} [TopologicalSpace X] [CompactSpace X] [NormedAddCommGroup W]

/-- Convert two one-point bounds on a neighborhood of the identity
into uniform two-point bounds in both directions over every bounded
parameter disk. -/
theorem holder_on_orbit (R : RightTranslations G X)
    (expY : U ≃ₜ G) (h₀ : expY 0 = 1) (hinv : ∀ v, expY (-v) = (expY v)⁻¹)
    (hm : ContDiff ℝ ∞ (fun p : U × U ↦ expY.symm (expY p.1 * expY p.2)))
    {i : Z →L[ℝ] U} (hi : Injective i) {Q : X → Z → X}
    (hQ : ∀ x z, Q x z = R.act (expY (i z)) x)
    (hj : Continuous (uncurry Q)) (hq : ∀ x, Injective (Q x))
    {e : X → W} (he : Continuous e) (he' : Injective e)
    {θ δ C : ℝ} (ht : 0 < θ) (hd : 0 < δ) (hc : 0 < C)
    (hf : ∀ x v, ‖v‖ ≤ δ → dist (e (R.act (expY v) x)) (e x) ≤ C * ‖v‖ ^ θ)
    (hb : ∀ x v, ‖v‖ ≤ δ → ‖v‖ ≤ C * dist (e (R.act (expY v) x)) (e x) ^ θ) :
    BoundedHolder (fun x ↦ e ∘ Q x) θ ∧ ∀ r : ℝ, 0 < r →
      ∃ L : ℝ, 0 < L ∧ ∀ x, ∀ u : Z, ‖u‖ ≤ r → ∀ w : Z, ‖w‖ ≤ r →
        ‖u - w‖ ≤ L * ‖e (Q x u) - e (Q x w)‖ ^ θ := by
  let := FiniteDimensional.proper ℝ Z
  let a := fun p : X × Z × Z ↦ ‖p.2.1 - p.2.2‖
  let b := fun p : X × Z × Z ↦ ‖e (Q p.1 p.2.1) - e (Q p.1 p.2.2)‖
  have ha : Continuous a := (continuous_snd.fst.sub continuous_snd.snd).norm
  have hbc : Continuous b := (((he.comp hj).comp (continuous_fst.prodMk continuous_snd.fst)).sub
    ((he.comp hj).comp (continuous_fst.prodMk continuous_snd.snd))).norm
  let S := fun r ↦ (univ : Set X) ×ˢ (closedBall (0 : Z) r ×ˢ closedBall (0 : Z) r)
  have hs (r) : IsCompact (S r) := isCompact_univ.prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have both (r : ℝ) (hr : 0 < r) :
      (∃ L : ℝ, 0 < L ∧ ∀ p ∈ S r, b p ≤ L * a p ^ θ) ∧
      (∃ L : ℝ, 0 < L ∧ ∀ p ∈ S r, a p ≤ L * b p ^ θ) := by
    obtain ⟨K, hk, hK⟩ := log_product_chord expY h₀ hinv hm hi hr
    have hpos (p : X × Z × Z) (h : δ / K ≤ a p) : 0 < a p := (div_pos hd hk).trans_le h
    have hshort (p : X × Z × Z) (hp : p ∈ S r) (ha' : a p ≤ δ / K) :
        b p ≤ C * K ^ θ * a p ^ θ ∧ a p ≤ K * C * b p ^ θ := by
      obtain ⟨x, u, w⟩ := p
      have hu : ‖u‖ ≤ r := by simpa only [mem_closedBall, dist_zero_right] using hp.2.1
      have hw : ‖w‖ ≤ r := by simpa only [mem_closedBall, dist_zero_right] using hp.2.2
      let z := expY.symm ((expY (i u))⁻¹ * expY (i w))
      obtain ⟨hz, hz'⟩ := hK u hu w hw
      have hl : ‖z‖ ≤ δ := hz.trans ((le_div_iff₀' hk).mp ha')
      have heq : R.act (expY z) (Q x u) = Q x w := by
        rw [hQ, hQ, ← R.mul]
        unfold z
        rw [expY.apply_symm_apply, mul_inv_cancel_left]
      have h₁ := hf (Q x u) z hl
      have h₂ := hb (Q x u) z hl
      rw [heq, dist_comm, dist_eq_norm] at h₁ h₂
      have h₃ := Real.rpow_le_rpow (norm_nonneg z) hz ht.le
      rw [Real.mul_rpow hk.le (norm_nonneg _)] at h₃
      rw [mul_assoc, mul_assoc K]
      exact ⟨h₁.trans (mul_le_mul_of_nonneg_left h₃ hc.le),
        hz'.trans (mul_le_mul_of_nonneg_left h₂ hk.le)⟩
    constructor
    · exact holder_over_compact (hs r) hbc ha ha (fun _ ↦ norm_nonneg _) ht
        (mul_pos hc (Real.rpow_pos_of_pos hk _)) (fun p _ h ↦ hpos p h)
        (fun p hp h ↦ (hshort p hp h).1)
    · refine holder_over_compact (hs r) ha hbc ha (fun _ ↦ norm_nonneg _) ht
        (mul_pos hk hc) ?_ (fun p hp h ↦ (hshort p hp h).2)
      rintro ⟨x, u, w⟩ _ h
      apply norm_pos_iff.mpr
      apply sub_ne_zero.mpr
      intro heq
      have hw : u = w := hq x (he' heq)
      exact (norm_pos_iff.mp (hpos _ h)) (sub_eq_zero.mpr hw)
  constructor
  · intro r hr
    obtain ⟨L, hl, h⟩ := (both r hr).1
    exact ⟨L, hl, fun x u hu w hw ↦ h (x, u, w)
      ⟨mem_univ _, by rwa [mem_closedBall, dist_zero_right],
        by rwa [mem_closedBall, dist_zero_right]⟩⟩
  · intro r hr
    obtain ⟨L, hl, h⟩ := (both r hr).2
    exact ⟨L, hl, fun x u hu w hw ↦ h (x, u, w)
      ⟨mem_univ _, by rwa [mem_closedBall, dist_zero_right],
        by rwa [mem_closedBall, dist_zero_right]⟩⟩

end SmoothDynamics.RankOne.Coarse
