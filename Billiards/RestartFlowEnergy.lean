module

public import Billiards.RestartFlowPolygon
public import Billiards.OpticsPath

/-!
# First variation of a reflected polygon

A one-sided estimate suffices. The normal jump of the velocity has
nonpositive scalar product with every admissible displacement, by
convexity. The remaining error of each length is quadratic in the
displacements. This formulation needs only Lipschitz dependence of the
vertices and does not differentiate the cap fixed point.
-/

@[expose] public section

noncomputable section
namespace Billiards.Flow

open Entropy Optics
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def X (f : Frame E) (p : E) : ℝ := ⟪p, f.H⟫_ℝ
def Y (f : Frame E) (p : E) : ℝ := ⟪p, f.V⟫_ℝ

@[simp] theorem X_coord (f : Frame E) (a y : ℝ) : X f (f.coord a y) = a := by
  have h : ⟪f.V, f.H⟫_ℝ = 0 := (real_inner_comm _ _).trans f.orth
  simp [X, Frame.coord, inner_add_left, real_inner_smul_left, h,
    f.h_unit]

@[simp] theorem Y_coord (f : Frame E) (a y : ℝ) : Y f (f.coord a y) = y := by
  simp [Y, Frame.coord, inner_add_left, real_inner_smul_left, f.orth,
    f.v_unit]

def leg (P : ℕ → E) (i : ℕ) : ℝ := ‖P (i+1) - P i‖

def subtotal (P : ℕ → E) (m : ℕ) : ℝ := ∑ i ∈ Finset.range m, leg P i

def entryTime (f : Frame E) (P : ℕ → E) : ℝ := 1/2 - X f (P 0)

def exitTime (f : Frame E) (P : ℕ → E) (n : ℕ) : ℝ := X f (P n) - 1/2

def duration (f : Frame E) (P : ℕ → E) (n : ℕ) : ℝ :=
  entryTime f P + subtotal P n + exitTime f P n

omit [InnerProductSpace ℝ E] in
@[simp] theorem subtotal_zero (P : ℕ → E) : subtotal P 0 = 0 := by simp [subtotal]

omit [InnerProductSpace ℝ E] in
theorem subtotal_succ (P : ℕ → E) (m : ℕ) :
    subtotal P (m+1) = subtotal P m + leg P m :=
  Finset.sum_range_succ _ _

theorem radial (v : E) : ⟪v, dir v⟫_ℝ = ‖v‖ := by
  by_cases h : v = 0
  · simp [h]
  calc
    _ = ⟪‖v‖ • dir v, dir v⟫_ℝ := by rw [rescale_dir]
    _ = _ := by rw [real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_dir (norm_pos_iff.mpr h)]; ring

theorem length_error {v : E} (hv : (1:ℝ)/2 ≤ ‖v‖) (w : E) :
    ‖w‖ - ‖v‖ ≤ ⟪w-v, dir v⟫_ℝ + 4 * ‖w-v‖ ^ 2 := by
  have h : ⟪v, dir w⟫_ℝ ≤ ‖v‖ := by
    have h₁ := (abs_le.mp (abs_real_inner_le_norm v (dir w))).2
    exact h₁.trans (by simpa using mul_le_mul_of_nonneg_left (norm_dir_le w) (norm_nonneg v))
  have hd := dir_dist_le hv w
  rw [norm_sub_rev (dir v), norm_sub_rev v] at hd
  have he := (abs_le.mp (abs_real_inner_le_norm (w-v) (dir w-dir v))).2
  rw [inner_sub_right, inner_sub_left w v (dir w), radial] at he
  nlinarith [mul_le_mul_of_nonneg_left hd (norm_nonneg (w-v))]

variable {O : Oval E} {f : Frame E} {P Q : ℕ → E} {n : ℕ} {y z y' z' : ℝ}

namespace Polygon

variable (h : Polygon O f n y z P)
include h

theorem leg_bound (i : ℕ) (hi : i < n) : (1:ℝ)/2 ≤ leg P i := by
  rw [leg, norm_sub_rev, ← dist_eq_norm]
  exact h.separation i hi

theorem distinct (i : ℕ) (hi : i < n) : P (i+1) ≠ P i :=
  sub_ne_zero.mp (norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2)
    (h.leg_bound i hi)))

theorem entry_bound : (1:ℝ) ≤ entryTime f P := by
  obtain ⟨a, ha, he⟩ := h.left
  rw [entryTime, he, X_coord]
  linarith

theorem exit_bound : (1:ℝ)/4 ≤ exitTime f P n := by
  obtain ⟨b, hb, he⟩ := h.right
  rw [exitTime, he, X_coord]
  linarith

theorem duration_bound : (1:ℝ) ≤ duration f P n := by
  have hs : 0 ≤ subtotal P n := Finset.sum_nonneg fun i _ => norm_nonneg _
  unfold duration
  linarith [h.entry_bound, h.exit_bound]

theorem incidence (i : ℕ) (hi : i ≤ n) :
    0 ≤ ⟪incoming f P i, O.normal (P i)⟫_ℝ := by
  by_cases he : i = 0
  · have hl : i < n := by have := h.count; omega
    have ho : ⟪outgoing f P n i, O.normal (P i)⟫_ℝ < 0 := by
      rw [outgoing, ite_eq_right hl.ne]
      exact O.transverse (h.boundary i hi) (h.boundary _ hl) (h.distinct i hl)
    rw [← h.reflects i hi, bounce, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, O.unit _ (h.boundary i hi)] at ho
    linarith
  · have he' : P (i-1) ≠ P i := by
      have e := h.distinct (i-1) (by omega)
      rw [show i-1+1 = i by omega] at e
      exact e.symm
    have ho := O.transverse (h.boundary i hi) (h.boundary (i-1) (by omega)) he'
    rw [dir_flip, inner_neg_left] at ho
    rw [incoming, ite_eq_right he]
    linarith

theorem support (i : ℕ) (hi : i ≤ n) (q : E) (hq : q ∈ O.body) :
    ⟪q-P i, incoming f P i⟫_ℝ ≤ ⟪q-P i, outgoing f P n i⟫_ℝ := by
  rw [← h.reflects i hi, bounce, inner_sub_right, real_inner_smul_right]
  have he := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (h.incidence i hi)) (O.support _ (h.boundary i hi) q hq)
  linarith

variable (k : Polygon O f n y' z' Q) {D : ℝ}
  (hd : ∀ i ≤ n, ‖Q i - P i‖ ≤ D)
include k hd

theorem variation (m : ℕ) (hm : m ≤ n) :
    subtotal Q m - subtotal P m ≤
      ⟪Q m - P m, incoming f P m⟫_ℝ - ⟪Q 0 - P 0, -f.H⟫_ℝ +
      (m : ℝ) * (16 * D^2) := by
  induction m with
  | zero => simp [incoming]
  | succ m ih =>
    have le : m < n := hm
    have hs := h.support m le.le (Q m) (O.boundary_inside (k.boundary _ le.le))
    rw [outgoing, ite_eq_right le.ne] at hs
    have hv := length_error (v := P (m+1)-P m) (h.leg_bound m le) (Q (m+1)-Q m)
    have e : Q (m+1) - Q m - (P (m+1) - P m) =
        (Q (m+1) - P (m+1)) - (Q m - P m) := by abel
    rw [e, inner_sub_left] at hv
    have hD := (norm_sub_le (Q (m+1)-P (m+1)) (Q m-P m)).trans
      (add_le_add (hd _ hm) (hd _ le.le))
    have hsquare := pow_le_pow_left₀ (norm_nonneg _) hD 2
    have ho : incoming f P (m+1) = dir (P (m+1) - P m) := by simp [incoming]
    rw [subtotal_succ, subtotal_succ, ho, Nat.cast_succ]
    unfold leg
    linarith [ih le.le]

theorem duration_diff :
    duration f Q n - duration f P n ≤ (n : ℝ) * (16 * D^2) := by
  have hs := h.support n le_rfl (Q n) (O.boundary_inside (k.boundary _ le_rfl))
  have hv := h.variation k hd n le_rfl
  rw [outgoing, ite_eq_left rfl] at hs
  simp only [inner_neg_right, inner_sub_left] at hs hv
  unfold duration entryTime exitTime X
  linarith

end Polygon
end Billiards.Flow
