module

public import SmoothDynamics.IntervalVelocity

/-!
# Intersecting a center graph and a transverse strong graph

The graph intersection calculation follows SWFlow, JZM 2612.0001.
Both endpoints need only lie on a common vertical segment of the
inner patch. The strong graph is parametrized from its endpoint on
that segment. We do not need the intersection itself to belong to the
inner patch. The target of the section can be any metric space.
-/

@[expose] public section

open Set SmoothDynamics
open scoped NNReal

namespace InvariantGraphs.CenterArc

variable {X Z : Type*} [MetricSpace Z] {arc : X → ℝ → X}
    {φ : X → Z} {chart : ℝ × ℝ → X} {g : ℝ → ℝ → ℝ} {K t y z : ℝ}

/-- A center curve through (t,y) and a transverse strong curve through
(t,z), written in the two opposite graph directions. The derivative
of the center slope is only controlled in the center direction. -/
structure Graphs (arc : X → ℝ → X) (φ : X → Z) (chart : ℝ × ℝ → X)
    (g : ℝ → ℝ → ℝ) (K t y z : ℝ) where
  d : ℝ
  height : |y - z| ≤ d
  center : ℝ → ℝ
  strong : ℝ → ℝ
  signed : ℝ → ℝ
  origin : center t = y ∧ strong z = t ∧ signed z = 0
  center_tangent : ∀ a ∈ Icc (t-d) (t+d),
    HasDerivAt center (g a (center a)) a ∧ |g a (center a)| ≤ 1/3
  curvature : ∀ a ∈ Icc (t-d) (t+d), ∃ b : ℝ,
    HasDerivAt (fun u => g u (center u)) b a ∧ |b| ≤ K
  strong_tangent : ∀ b ∈ Icc (z-2*d) (z+2*d), ∃ α : ℝ, HasDerivAt strong α b ∧ |α| ≤ 1/3
  strong_speed : ∀ b ∈ Icc (z-2*d) (z+2*d), ∃ α : ℝ, HasDerivAt signed α b ∧ |α| ≤ K
  strong_arc : ∀ b ∈ Icc (z-2*d) (z+2*d),
    chart (strong b,b) = arc (chart (t,z)) (signed b)
  comparison : ∀ b ∈ Icc (z-2*d) (z+2*d),
    dist (g (strong b) b) (g t z) ≤ K * dist (φ (chart (t,z))) (φ (chart (strong b,b)))

/-- Intersect the two graphs by the intermediate value theorem and
bound both legs by mean value estimates on their defining intervals. -/
theorem Graphs.meet (H : Graphs arc φ chart g K t y z) :
    ∃ w : ℝ × ℝ, ∃ s : ℝ, chart w = arc (chart (t,z)) s ∧
      3 * |y - w.2| ≤ |t - w.1| ∧ 3 * |t - w.1| ≤ |w.2 - z| ∧
      |s| ≤ K * |w.2 - z| ∧
      dist (g t y) (g w.1 w.2) ≤ K * |t - w.1| ∧
      dist (g w.1 w.2) (g t z) ≤ K * dist (φ (chart (t,z))) (φ (chart w)) := by
  have hd := (abs_nonneg _).trans H.height
  let I := Icc (t-H.d) (t+H.d)
  let J := Icc (z-2*H.d) (z+2*H.d)
  have ht : t ∈ I := ⟨by linarith, by linarith⟩
  have hz : z ∈ J := ⟨by linarith, by linarith⟩
  have hI : t-H.d ≤ t+H.d := by linarith
  obtain ⟨hc, hcb⟩ := slope_bound (u := H.center) (L := 1/3)
    (fun a ha => ⟨_, H.center_tangent a ha⟩)
  obtain ⟨hs, hsb⟩ := slope_bound H.strong_tangent
  have h₁ (a : ℝ) (ha : a ∈ I) : 3*|y - H.center a| ≤ |t-a| := by
    have hh := hcb t ht a ha
    rw [H.origin.1] at hh
    linarith
  have h₂ (b : ℝ) (hb : b ∈ J) : 3*|t - H.strong b| ≤ |b-z| := by
    have hh := hsb z hz b hb
    rw [H.origin.2.1, abs_sub_comm z b] at hh
    linarith
  have hmap : MapsTo H.center I J := by
    intro a ha
    have ha' : |t-a| ≤ H.d := abs_le.mpr ⟨by linarith [ha.2], by linarith [ha.1]⟩
    have hb := abs_le.mp ((show |y - H.center a| ≤ H.d from by linarith [h₁ a ha]))
    obtain ⟨hl, hu⟩ := abs_le.mp H.height
    exact ⟨by linarith, by linarith⟩
  have hfixed (a : ℝ) (ha : a ∈ I) : H.strong (H.center a) ∈ I := by
    have hb := hmap ha
    have hb' : |H.center a-z| ≤ 2*H.d :=
      abs_le.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩
    obtain ⟨hl, hu⟩ := abs_le.mp (show |t - H.strong (H.center a)| ≤ H.d by
      linarith [h₂ _ hb])
    exact ⟨by linarith, by linarith⟩
  have hex := intermediate_value_Icc hI (continuousOn_id.sub (hs.comp hc hmap))
  obtain ⟨a, ha, he⟩ := hex (show (0:ℝ) ∈ _ from
    ⟨sub_nonpos.mpr (hfixed _ (left_mem_Icc.mpr hI)).1,
      sub_nonneg.mpr (hfixed _ (right_mem_Icc.mpr hI)).2⟩)
  have hfix : H.strong (H.center a) = a := (sub_eq_zero.mp he).symm
  have hb := hmap ha
  have he₂ := h₂ _ hb
  have harc := H.strong_arc _ hb
  have hcomp := H.comparison _ hb
  rw [hfix] at he₂ harc hcomp
  have hspeed := (slope_bound H.strong_speed).2 _ hb z hz
  rw [H.origin.2.2, sub_zero] at hspeed
  refine ⟨(a,H.center a), H.signed (H.center a),
    harc, h₁ a ha, he₂, hspeed, ?_, hcomp⟩
  have hh := (slope_bound H.curvature).2 t ht a ha
  rw [H.origin.1] at hh
  rwa [Real.dist_eq]

/-- The directions of the two legs are transverse. No Lipschitz bound for
either holonomy is needed to control their lengths. -/
theorem cone_lengths {t y z a b : ℝ} (h₁ : 3 * |y - b| ≤ |t - a|)
    (h₂ : 3 * |t - a| ≤ |b - z|) :
    |b - z| ≤ 2 * |y - z| ∧ |t - a| ≤ 2 * |y - z| := by
  have h := abs_sub_le b y z
  rw [abs_sub_comm b y] at h
  constructor <;> linarith [abs_nonneg (y-z)]

theorem Graphs.slope (H : Graphs arc φ chart g K t y z) : |g t y| ≤ 1/3 := by
  have hd := (abs_nonneg _).trans H.height
  have hs := (H.center_tangent t ⟨by linarith,by linarith⟩).2
  rwa [H.origin.1] at hs

/-- For a short strong displacement use the given estimate. For a long
displacement use transversality and bounded slopes. Thus any fixed
positive radius of validity suffices. -/
theorem vertical_of_bound {W : Set (ℝ × ℝ)} {B R : ℝ}
    (graphs : ∀ t y z : ℝ, (t,y) ∈ W → (t,z) ∈ W → Nonempty (Graphs arc φ chart g K t y z))
    (hK : 0 ≤ K) (hB : 0 ≤ B) (hR : 0 < R)
    (hb : ∀ p ∈ W, ∀ s : ℝ, |s| < R →
      dist (φ (chart p)) (φ (arc (chart p) s)) ≤ B * |s|) :
    ∃ L : ℝ≥0, ∀ t, LipschitzOnWith L (g t) {y | (t,y) ∈ W} := by
  refine ⟨⟨max (2*K + 2*K^2*B) (2*K/R), by positivity⟩, fun t =>
    lipschitzOnWith_iff_dist_le_mul.mpr fun y hy z hz => ?_⟩
  obtain ⟨G⟩ := graphs t y z hy hz
  obtain ⟨w,s,he,h₁,h₂,h₃,h₄,h₅⟩ := G.meet
  obtain ⟨hl,hr⟩ := cone_lengths h₁ h₂
  have hs := h₃.trans (mul_le_mul_of_nonneg_left hl hK)
  rw [Real.dist_eq y z]
  rcases lt_or_ge |s| R with hs' | hs'
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
    rw [he] at h₅
    refine (dist_triangle _ (g w.1 w.2) _).trans ?_
    calc
      _ ≤ K * (2 * |y-z|) + K * (B * (K * (2 * |y-z|))) :=
        add_le_add (h₄.trans (mul_le_mul_of_nonneg_left hr hK))
          (h₅.trans (mul_le_mul_of_nonneg_left
            ((hb (t,z) hz s hs').trans (mul_le_mul_of_nonneg_left hs hB)) hK))
      _ = _ := by ring
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
    obtain ⟨H⟩ := graphs t z z hz hz
    have hdist : dist (g t y) (g t z) ≤ 1 := by
      rw [Real.dist_eq]
      exact (abs_sub _ _).trans (by linarith [G.slope,H.slope])
    refine hdist.trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hR]
    exact (one_mul R).le.trans ((hs'.trans hs).trans_eq (by ring))

end InvariantGraphs.CenterArc
