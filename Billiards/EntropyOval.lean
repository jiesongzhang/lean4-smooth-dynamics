module

public import Billiards.Optics

/-!
# Collision map of a strictly convex body

An outward unit normal field is supplied on the boundary. We construct
the collision map by selecting the next point on the outgoing ray.
Strict convexity makes this point unique, as every intervening point is
interior. The extension to rays with no next boundary point will never be
used on a trajectory. No regularity of this extension is required.
-/

@[expose] public section

noncomputable section
namespace Billiards.Entropy

open Billiards.Optics
open scoped Classical InnerProductSpace

structure Oval (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  body : Set E
  compact : IsCompact body
  strict : StrictConvex ℝ body
  normal : E → E
  continuous : ContinuousOn normal (frontier body)
  unit : ∀ p ∈ frontier body, ‖normal p‖ = 1
  support : ∀ p ∈ frontier body, ∀ q ∈ body, ⟪q-p, normal p⟫_ℝ ≤ 0

namespace Oval

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (O : Oval E) {p q r : E}

theorem boundary_inside (hp : p ∈ frontier O.body) : p ∈ O.body :=
  O.compact.isClosed.closure_subset hp.1

theorem boundary_compact : IsCompact (frontier O.body) :=
  O.compact.of_isClosed_subset isClosed_frontier (fun _ hp => O.boundary_inside hp)

theorem no_intervening (hp : p ∈ frontier O.body) (hq : q ∈ frontier O.body)
    (hr : r ∈ frontier O.body) (hne : q ≠ p) (eq : dir (q - p) = dir (r - p))
    (lt : ‖q - p‖ < ‖r - p‖) : False := by
  have hq' := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hr' := hq'.trans lt
  have hpr : p ≠ r := (sub_ne_zero.mp (norm_pos_iff.mp hr')).symm
  let t := ‖q-p‖ / ‖r-p‖
  have ht : 0 < t := div_pos hq' hr'
  have ht' : t < 1 := (div_lt_one hr').mpr lt
  have combo : (1-t) • p + t • r = q := by
    calc
      _ = p + t • (r-p) := by rw [sub_smul, one_smul, smul_sub]; abel
      _ = p + ‖q-p‖ • dir (r-p) := by rw [dir, smul_smul, ← div_eq_mul_inv]
      _ = q := by rw [← eq, rescale_dir]; abel
  exact hq.2 (O.strict.openSegment_subset (O.boundary_inside hp) (O.boundary_inside hr)
    hpr ⟨1-t, t, sub_pos.mpr ht', ht, by ring, combo⟩)

/-- A ray starting at the boundary has at most one further boundary point. -/
theorem unique_hit (hp : p ∈ frontier O.body) (hq : q ∈ frontier O.body)
    (hr : r ∈ frontier O.body) (hqp : q ≠ p) (hrp : r ≠ p)
    (eq : dir (q - p) = dir (r - p)) : q = r := by
  rcases lt_trichotomy ‖q-p‖ ‖r-p‖ with h | h | h
  · exact (O.no_intervening hp hq hr hqp eq h).elim
  · have h' := rescale_dir (q-p)
    rw [h, eq, rescale_dir] at h'
    simpa only [sub_add_cancel] using congrArg (fun z => z + p) h'.symm
  · exact (O.no_intervening hp hr hq hrp eq.symm h).elim

def hits (z : E × E) : Set E :=
  {q | q ∈ frontier O.body ∧ q ≠ z.1 ∧ dir (q - z.1) = z.2}

def hit (z : E × E) : E :=
  if h : (O.hits z).Nonempty then h.choose else z.1

/-- The collision map, with outgoing velocity recorded. -/
def collision (z : E × E) : E × E :=
  (O.hit z, bounce z.2 (O.normal (O.hit z)))

theorem hit_chord (hp : p ∈ frontier O.body) (hq : q ∈ frontier O.body) (hne : q ≠ p) :
    O.hit (p, dir (q-p)) = q := by
  have ex : (O.hits (p, dir (q-p))).Nonempty := ⟨q, hq, hne, rfl⟩
  unfold hit
  split
  · rename_i h
    exact O.unique_hit hp h.choose_spec.1 hq h.choose_spec.2.1 hne h.choose_spec.2.2
  · contradiction

theorem collision_chord (hp : p ∈ frontier O.body) (hq : q ∈ frontier O.body)
    (hne : q ≠ p) :
    O.collision (p, dir (q-p)) = (q, bounce (dir (q-p)) (O.normal q)) := by
  rw [collision, O.hit_chord hp hq hne]

/-- Interior points lie strictly on the inside of every supporting line. -/
theorem strict_support (hp : p ∈ frontier O.body) (hq : q ∈ interior O.body) :
    ⟪q-p, O.normal p⟫_ℝ < 0 := by
  obtain ⟨ε, hε, inside⟩ := Metric.isOpen_iff.mp isOpen_interior q hq
  have h : q + (ε/2) • O.normal p ∈ Metric.ball q ε := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, O.unit p hp,
      Real.norm_eq_abs, abs_of_pos (by positivity : 0 < ε / 2)]
    linarith
  have hs := O.support p hp _ (interior_subset (inside h))
  rw [add_sub_right_comm, inner_add_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, O.unit p hp] at hs
  linarith

theorem transverse (hp : p ∈ frontier O.body) (hq : q ∈ frontier O.body) (hne : q ≠ p) :
    ⟪dir (q-p), O.normal p⟫_ℝ < 0 := by
  have hm := O.strict.openSegment_subset (O.boundary_inside hp) (O.boundary_inside hq)
    hne.symm (show ((1:ℝ)/2) • p + ((1:ℝ)/2) • q ∈ openSegment ℝ p q from
      ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, rfl⟩)
  have hs := O.strict_support hp hm
  rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left] at hs
  rw [dir, real_inner_smul_left, inner_sub_left]
  exact mul_neg_of_pos_of_neg (inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
    (by linarith)

end Oval
end Billiards.Entropy
