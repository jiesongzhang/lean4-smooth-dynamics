module

public import Billiards.OpticsParabola
public import Billiards.OpticsUniform

@[expose] public section

/-!
# From the circular arcs to the two endpoint slope functions

The two endpoints vary in fixed balls of radius 1/64. The true finite
paths give slope functions bounded by one, uniformly Lipschitz in the
endpoint positions, and exponentially close to the decoupled ones.
-/

noncomputable section
open scoped InnerProductSpace

namespace Billiards.Optics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ρ : ℝ} {e : Axis E}

namespace Endpoint

/-- The direction from the endpoint to the adjacent cap impact. -/
def ray (A : Endpoint e) (ρ : ℝ) (n : E) := dir (chord ρ (e.vec - A.pt) n 0)

theorem ray_unit (A : Endpoint e) (hr : |ρ| ≤ (1:ℝ)/1024) {n : E}
    (hn : ‖n‖ ≤ 1) : ‖A.ray ρ n‖ = 1 :=
  chord_unit hr A.length hn (by simp)

theorem ray_forward (A : Endpoint e) (h : Axis E) (ho : ⟪e.vec,h.vec⟫_ℝ = 0)
    (ha : ‖A.pt - -h.vec‖ ≤ (1:ℝ)/64) (hr : |ρ| ≤ (1:ℝ)/1024)
    {n : E} (hn : ‖n‖ ≤ 1) : 0 ≤ ⟪A.ray ρ n,h.vec⟫_ℝ := by
  have hi := real_inner_le_norm (A.pt - -h.vec) h.vec
  rw [inner_sub_left, inner_neg_left, real_inner_self_eq_norm_sq, h.unit] at hi
  have hp := chord_perturb hr (e.vec - A.pt) hn (by simp : ‖(0:E)‖ ≤ 1)
  have hj := real_inner_le_norm ((e.vec - A.pt) - chord ρ (e.vec - A.pt) n 0) h.vec
  rw [inner_sub_left, inner_sub_left, ho, h.unit,
    norm_sub_rev (e.vec - A.pt) (chord ρ (e.vec - A.pt) n 0)] at hj
  rw [ray, dir, real_inner_smul_left]
  exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (by linarith)

end Endpoint

namespace Frame

variable (f : Frame E)

def horizontal : Axis E := ⟨f.H, f.h_unit⟩
def vertical : Axis E := ⟨f.V, f.v_unit⟩

/-- Both side endpoints at a given parameter. -/
structure Ports (f : Frame E) where
  A : Endpoint f.vertical
  B : Endpoint f.vertical.opp
  nearA : ‖A.pt - -f.H‖ ≤ (1:ℝ)/64
  nearB : ‖B.pt - f.H‖ ≤ (1:ℝ)/64

def ports (a b : E) (ha : ‖a - -f.H‖ ≤ (1:ℝ)/64)
    (hb : ‖b - f.H‖ ≤ (1:ℝ)/64) : Ports f where
  A := Endpoint.near f.vertical f.horizontal.opp
    (by change ⟪-f.H,f.V⟫_ℝ = 0; rw [inner_neg_left, f.orth, neg_zero]) a ha
  B := Endpoint.near f.vertical.opp f.horizontal
    (by change ⟪f.H,-f.V⟫_ℝ = 0; rw [inner_neg_right, f.orth, neg_zero]) b hb
  nearA := ha
  nearB := hb

namespace Ports

variable {f : Frame E} (p : Ports f)

theorem upper_forward (hr : |ρ| ≤ (1:ℝ)/1024) {n : E} (hn : ‖n‖ ≤ 1) :
    0 ≤ ⟪p.A.ray ρ n,f.H⟫_ℝ := by
  apply p.A.ray_forward f.horizontal _ p.nearA hr hn
  change ⟪f.V,f.H⟫_ℝ = 0
  rw [real_inner_comm, f.orth]

theorem lower_forward (hr : |ρ| ≤ (1:ℝ)/1024) {n : E} (hn : ‖n‖ ≤ 1) :
    0 ≤ ⟪-p.B.ray ρ n,f.H⟫_ℝ := by
  have ho : ⟪f.vertical.opp.vec,f.horizontal.opp.vec⟫_ℝ = 0 := by
    change ⟪-f.V,-f.H⟫_ℝ = 0
    rw [inner_neg_left, inner_neg_right, neg_neg, real_inner_comm, f.orth]
  have hb : ‖p.B.pt - -f.horizontal.opp.vec‖ ≤ (1:ℝ)/64 := by
    rw [Axis.opp_vec, neg_neg]
    exact p.nearB
  have ht := p.B.ray_forward f.horizontal.opp ho hb hr hn
  change 0 ≤ ⟪p.B.ray ρ n,-f.H⟫_ℝ at ht
  rw [inner_neg_right] at ht
  rw [inner_neg_left]
  exact ht

variable [CompleteSpace E] (hr : |ρ| ≤ (1:ℝ)/1024) (d : ℕ)

def chain := normals (p.A.segment p.B d) hr
def u : E := p.A.ray ρ (p.chain hr d 0)
def w : E := -p.B.ray ρ (p.chain hr d d)
def slopes : ℝ × ℝ := (f.slope (p.u hr d), f.slope (p.w hr d))

theorem solved : Solves (p.A.segment p.B d) ρ (p.chain hr d) :=
  normals_solve _ hr

theorem u_unit : ‖p.u hr d‖ = 1 := p.A.ray_unit hr ((p.solved hr d).bound _)

theorem w_unit : ‖p.w hr d‖ = 1 := by
  rw [w, norm_neg]
  exact p.B.ray_unit hr ((p.solved hr d).bound _)

theorem u_forward : 0 ≤ ⟪p.u hr d, f.H⟫_ℝ :=
  p.upper_forward hr ((p.solved hr d).bound _)

theorem w_forward : 0 ≤ ⟪p.w hr d, f.H⟫_ℝ :=
  p.lower_forward hr ((p.solved hr d).bound _)

theorem slopes_bound : ‖p.slopes hr d‖ ≤ 1 := by
  rw [slopes, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le (f.slope_abs (p.u_forward hr d) (p.u_unit hr d).le)
    (f.slope_abs (p.w_forward hr d) (p.w_unit hr d).le)

theorem slopes_lipschitz (q : Ports f) :
    ‖p.slopes hr d - q.slopes hr d‖ ≤ 10 * p.A.error q.A p.B q.B := by
  have h := p.A.segment_close q.A p.B q.B d
  have hx := p.solved hr d
  have hy := q.solved hr d
  have h0 : ‖(0:E) - 0‖ ≤ 64 * p.A.error q.A p.B q.B := by
    rw [sub_self, norm_zero]
    exact mul_nonneg (by norm_num) (p.A.error_ge q.A p.B q.B)
  have hu : ‖p.u hr d - q.u hr d‖ ≤ 5 * p.A.error q.A p.B q.B :=
    chord_stability hr p.A.length (hx.bound 0) (by simp)
      (hy.bound 0) (by simp)
      (p.A.start_close q.A (le_add_of_nonneg_right (norm_nonneg
        (p.B.pt - q.B.pt)))).left (hx.stability hy hr h 0) h0
  have hw : ‖p.w hr d - q.w hr d‖ ≤ 5 * p.A.error q.A p.B q.B := by
    rw [w, w, neg_sub_neg, norm_sub_rev]
    exact chord_stability hr p.B.length (hx.bound d) (by simp)
      (hy.bound d) (by simp)
      (p.B.finish_close q.B (le_add_of_nonneg_left (norm_nonneg
        (p.A.pt - q.A.pt)))).right (hx.stability hy hr h d) h0
  change ‖(f.slope (p.u hr d) - f.slope (q.u hr d),
    f.slope (p.w hr d) - f.slope (q.w hr d))‖ ≤ _
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  apply max_le
  · linarith [f.slope_lipschitz (p.u_forward hr d) (q.u_forward hr d) (q.u_unit hr d).le]
  · linarith [f.slope_lipschitz (p.w_forward hr d) (q.w_forward hr d) (q.w_unit hr d).le]

theorem u_eq :
    p.u hr d = dir (f.vertical.impact ρ (p.chain hr d) 0 - p.A.pt) := by
  unfold u Endpoint.ray
  congr 1
  simp [Axis.impact, chord]
  abel

theorem w_eq (hd : d%2 = 1) :
    p.w hr d = dir (p.B.pt - f.vertical.impact ρ (p.chain hr d) d) := by
  rw [dir_flip p.B.pt, w, Endpoint.ray]
  congr 2
  simp [Axis.impact, f.vertical.alt_odd hd, chord]
  abel

theorem slopes_decay (hd : d%2 = 1) :
    |(p.slopes hr d).1 - f.slope (p.A.uLimit hr)| +
    |(p.slopes hr d).2 - f.slope (p.B.wLimit hr)| ≤ ((1:ℝ)/2)^(d+1) := by
  have hx := p.solved hr d
  have h₁ := p.A.first_velocity p.B hr hx
  have h₂ := p.A.last_velocity p.B hd hr hx
  rw [← p.u_eq hr d] at h₁
  rw [← p.w_eq hr d hd] at h₂
  have hu : 0 ≤ ⟪p.A.uLimit hr,f.H⟫_ℝ :=
    p.upper_forward hr ((normals_solve p.A.leftHalf hr).bound 0)
  have hw : 0 ≤ ⟪p.B.wLimit hr,f.H⟫_ℝ :=
    p.lower_forward hr ((normals_solve p.B.rightHalf hr).bound 0)
  have hn : ‖p.B.wLimit hr‖ ≤ 1 := by
    rw [Endpoint.wLimit, norm_neg]
    exact norm_dir_le _
  have hl := f.slope_lipschitz (p.u_forward hr d) hu (norm_dir_le _)
  have hq := f.slope_lipschitz (p.w_forward hr d) hw hn
  unfold tail at h₁ h₂
  rw [pow_succ]
  change |f.slope (p.u hr d) - f.slope (p.A.uLimit hr)| +
    |f.slope (p.w hr d) - f.slope (p.B.wLimit hr)| ≤ _
  linarith [show 0 ≤ ((1:ℝ)/2)^d by positivity]

end Ports

end Frame

end Billiards.Optics
