module

public import Billiards.OpticsChain

@[expose] public section

/-!
# Alternating circular caps

The two cap centers are e and -e. Indexing starts at 0 and ends at d,
where d is odd, so there are d+1 reflections. The endpoints have
explicit neighborhoods of the positions in §3. The two semi-infinite
problems are independent of d. Comparison with the doubly infinite
solution controls the middle of every path.
-/

noncomputable section

open scoped InnerProductSpace

namespace Billiards.Optics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- One cap center and the direction of its outward pole. -/
structure Axis (E : Type*) [NormedAddCommGroup E] where
  vec : E
  unit : ‖vec‖ = 1

namespace Axis

variable (e : Axis E)

section
omit [InnerProductSpace ℝ E]

def opp : Axis E := ⟨-e.vec, by rw [norm_neg, e.unit]⟩

@[simp] theorem opp_vec : e.opp.vec = -e.vec := rfl

@[simp] theorem opp_opp : e.opp.opp = e := by
  cases e
  simp [opp]

def alt (i : ℤ) : Axis E := if i % 2 = 0 then e else e.opp

@[simp] theorem alt_zero : e.alt 0 = e := by simp [alt]

theorem alt_next (i : ℤ) : e.alt (i+1) = (e.alt i).opp := by
  by_cases hi : i % 2 = 0
  · simp [alt, hi, show (i+1)%2 ≠ 0 by omega]
  · simp [alt, hi, show (i+1)%2 = 0 by omega]

theorem alt_prev (i : ℤ) : e.alt (i-1) = (e.alt i).opp := by
  by_cases hi : i % 2 = 0
  · simp [alt, hi, show (i-1)%2 ≠ 0 by omega]
  · simp [alt, hi, show (i-1)%2 = 0 by omega]

theorem alt_odd {d : ℕ} (hd : d%2 = 1) : e.alt (d:ℤ) = e.opp := by
  simp [alt, show (d:ℤ)%2 ≠ 0 by omega]

theorem alt_shift {d : ℕ} (hd : d%2 = 1) (i : ℤ) :
    e.alt (i+d) = e.opp.alt i := by
  by_cases hi : i % 2 = 0
  · simp [alt, hi, show (i+(d:ℤ))%2 ≠ 0 by omega]
  · simp [alt, hi, show (i+(d:ℤ))%2 = 0 by omega]

end

def diam : E := (2:ℝ) • e.vec

theorem diam_length : 1 ≤ ‖e.diam‖ := by
  rw [diam, norm_smul, Real.norm_eq_abs, e.unit]
  norm_num

theorem unit_smul {r : ℝ} (hr : 0 < r) : dir (r • e.vec) = e.vec := by
  rw [dir, norm_smul, Real.norm_eq_abs, abs_of_pos hr, e.unit, mul_one, smul_smul,
    inv_mul_cancel₀ hr.ne', one_smul]

@[simp] theorem dir_diam : dir e.diam = e.vec := e.unit_smul (by norm_num)

def core : Site E where
  row := {
    a := e.diam
    b := e.diam
    leftLength := e.diam_length
    rightLength := e.diam_length
    aperture := by rw [dir_diam, real_inner_self_eq_norm_sq, e.unit]; norm_num }
  usePrev := true
  useNext := true

def infinite (i : ℤ) : Site E := (e.alt i).core

theorem pole_chord {ρ : ℝ} (hr : |ρ| ≤ (1:ℝ)/1024) :
    dir (chord ρ e.diam e.vec (-e.vec)) = e.vec := by
  rw [chord, diam, sub_neg_eq_add, ← two_smul ℝ e.vec, smul_smul, ← add_smul]
  exact e.unit_smul (by linarith [(abs_le.mp hr).1])

theorem vertical {ρ : ℝ} (hr : |ρ| ≤ (1:ℝ)/1024) :
    Solves e.infinite ρ (fun i => (e.alt i).vec) := by
  intro i
  change (e.alt i).vec = dir
    (dir (chord ρ (e.alt i).diam (e.alt i).vec (e.alt (i-1)).vec) +
     dir (chord ρ (e.alt i).diam (e.alt i).vec (e.alt (i+1)).vec))
  rw [alt_prev, alt_next, opp_vec, pole_chord _ hr, ← two_smul ℝ (e.alt i).vec]
  exact ((e.alt i).unit_smul (by norm_num)).symm

end Axis

/-- A prescribed endpoint for the side adjacent to cap center e. -/
structure Endpoint (e : Axis E) where
  pt : E
  length : 1 ≤ ‖e.vec - pt‖
  angle : (3:ℝ)/5 ≤ ⟪dir (e.vec - pt), e.vec⟫_ℝ

namespace Endpoint

variable {e : Axis E}

/-- In the plane, every point at distance at most 1/64 from either
horizontal unit vector is admissible relative to a vertical cap. -/
def near (e : Axis E) (base : Axis E) (h : ⟪base.vec,e.vec⟫_ℝ = 0)
    (a : E) (ha : ‖a - base.vec‖ ≤ (1:ℝ)/64) : Endpoint e := by
  have hsq := norm_sub_sq_real e.vec base.vec
  rw [e.unit, base.unit, real_inner_comm, h] at hsq
  have hlo : (7:ℝ)/5 ≤ ‖e.vec - base.vec‖ := by
    nlinarith [norm_nonneg (e.vec - base.vec)]
  have hhi : ‖e.vec - base.vec‖ ≤ (3:ℝ)/2 := by nlinarith
  have hlen : 1 ≤ ‖e.vec - a‖ := by
    linarith [norm_sub_le_norm_sub_add_norm_sub e.vec a base.vec]
  have hu : ‖e.vec - a‖ ≤ (3:ℝ)/2 + 1/64 := by
    have hh := norm_sub_le_norm_sub_add_norm_sub e.vec base.vec a
    rw [norm_sub_rev base.vec a] at hh
    linarith
  have hi := real_inner_le_norm (a - base.vec) e.vec
  rw [inner_sub_left, h, e.unit] at hi
  refine ⟨a, hlen, ?_⟩
  rw [dir, real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq,
    e.unit, inv_mul_eq_div, le_div_iff₀ (by linarith : 0 < ‖e.vec - a‖)]
  linarith

def start (A : Endpoint e) : Site E where
  row := {
    a := e.vec - A.pt
    b := e.diam
    leftLength := A.length
    rightLength := e.diam_length
    aperture := by rw [Axis.dir_diam]; exact A.angle }
  usePrev := false
  useNext := true

def finish (A : Endpoint e) : Site E where
  row := {
    a := e.diam
    b := e.vec - A.pt
    leftLength := e.diam_length
    rightLength := A.length
    aperture := by rw [Axis.dir_diam, real_inner_comm]; exact A.angle }
  usePrev := true
  useNext := false

def leftHalf (A : Endpoint e) (i : ℤ) : Site E :=
  if i = 0 then A.start else e.infinite i

def rightHalf (B : Endpoint e) (i : ℤ) : Site E :=
  if i = 0 then B.finish else e.infinite i

def segment (A : Endpoint e) (B : Endpoint e.opp) (d : ℕ) (i : ℤ) : Site E :=
  if i = 0 then A.start else if i = (d:ℤ) then B.finish else e.infinite i

variable (A : Endpoint e) (B : Endpoint e.opp)
variable {ρ : ℝ} {d : ℕ} {x : ℤ → E}

theorem start_site (d : ℕ) : A.segment B d 0 = A.start := by simp [segment]

theorem finish_site (hd : d%2 = 1) : A.segment B d d = B.finish := by
  rw [segment, ite_eq_right (show (d:ℤ) ≠ 0 by omega), ite_eq_left rfl]

theorem core_site {i : ℤ} (hi : 0 < i) (hj : i < (d:ℤ)) :
    A.segment B d i = (e.alt i).core := by
  simp [segment, Axis.infinite, hi.ne', hj.ne]

/-- The last prescription can influence the first normal only at order
2^(-d). The half-chain does not depend on the number of reflections. -/
theorem left_decay (hr : |ρ| ≤ (1:ℝ)/1024) (hx : Solves (A.segment B d) ρ x)
    {y : ℤ → E} (hy : Solves A.leftHalf ρ y) : ‖x 0 - y 0‖ ≤ tail d := by
  apply hx.localization hy hr 0 d
  intro j _ hj
  simp [segment, leftHalf, show j ≠ (d:ℤ) by omega]

theorem right_decay (hr : |ρ| ≤ (1:ℝ)/1024) (hd : d%2 = 1)
    (hx : Solves (A.segment B d) ρ x)
    {y : ℤ → E} (hy : Solves B.rightHalf ρ y) : ‖x d - y 0‖ ≤ tail d := by
  have h := hx.shift (d:ℤ)
  have ht : ‖x (0+(d:ℤ)) - y 0‖ ≤ tail d := by
    apply h.localization hy hr 0 d
    intro j hj _
    simp [segment, rightHalf, Axis.infinite, show j + (d:ℤ) ≠ 0 by omega, e.alt_shift hd]
  simpa using ht

/-- Control of every normal in the middle. The distance to the closer
end is measured in sites rather than arc length. -/
theorem center_decay (hr : |ρ| ≤ (1:ℝ)/1024) (hx : Solves (A.segment B d) ρ x)
    (i : ℕ) (hi : i ≤ d) :
    ‖x i - (e.alt i).vec‖ ≤ tail (min i (d-i)) := by
  apply hx.localization (e.vertical hr) hr i (min i (d-i))
  intro j hj hk
  exact A.core_site B (by omega) (by omega)

end Endpoint

end Billiards.Optics
