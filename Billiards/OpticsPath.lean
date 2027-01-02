module

public import Billiards.OpticsCaps

@[expose] public section

/-!
# Specular paths on the circular arcs

This file reconstructs genuine polygonal paths from the solved normal
equations. In particular the two orientations of every interior link
come from the same two points. Only the cap reflections are treated here.
-/

noncomputable section

open scoped InnerProductSpace

namespace Billiards.Optics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ρ : ℝ} {d : ℕ} {e : Axis E} {x : ℤ → E}

theorem dir_flip (p q : E) : dir (p - q) = -dir (q - p) := by
  rw [dir, dir, norm_sub_rev p q, ← smul_neg, neg_sub]

/-- A link as seen from its terminal vertex. -/
def leftLink (S : ℤ → Site E) (ρ : ℝ) (x : ℤ → E) (i : ℤ) : E :=
  chord ρ (S i).row.a (x i) (pick (S i).usePrev (x (i-1)))

/-- The next link, with orientation reversed. -/
def rightLink (S : ℤ → Site E) (ρ : ℝ) (x : ℤ → E) (i : ℤ) : E :=
  chord ρ (S i).row.b (x i) (pick (S i).useNext (x (i+1)))

theorem Solves.reflection {S : ℤ → Site E} (hx : Solves S ρ x)
    (hr : |ρ| ≤ (1:ℝ)/1024) (i : ℤ) :
    (1:ℝ)/2 ≤ ‖leftLink S ρ x i‖ ∧ (1:ℝ)/2 ≤ ‖rightLink S ρ x i‖ ∧
    (22:ℝ)/25 ≤ ⟪dir (leftLink S ρ x i), x i⟫_ℝ ∧
    bounce (dir (leftLink S ρ x i)) (x i) = -dir (rightLink S ρ x i) ∧
    (87:ℝ)/100 ≤ ⟪dir (S i).row.a, x i⟫_ℝ ∧
    (87:ℝ)/100 ≤ ⟪dir (S i).row.b, x i⟫_ℝ := by
  have hy := pick_bound (S i).usePrev (hx.bound (i-1))
  have hz := pick_bound (S i).useNext (hx.bound (i+1))
  have hu := (S i).row.incidence hr (hx.bound i) hy hz
  have hv := (S i).row.specular hr (hx.bound i) hy hz
  have hw := (S i).row.normal_cone hr (hx.bound i) hy hz
  have h := hx i
  unfold sweep at h
  rw [← h] at hu hv hw
  exact ⟨chord_length hr (S i).row.leftLength (hx.bound i) hy,
    chord_length hr (S i).row.rightLength (hx.bound i) hz, hu, hv, hw⟩

/-- Actual vertex on the cap. -/
def Axis.impact (e : Axis E) (ρ : ℝ) (x : ℤ → E) (i : ℤ) : E :=
  (e.alt i).vec + ρ • x i

theorem Axis.link (e : Axis E) (ρ : ℝ) (u v : E) :
    chord ρ e.diam u v = (e.vec + ρ • u) - (e.opp.vec + ρ • v) := by
  rw [chord, diam, two_smul, opp_vec, smul_sub]
  abel

namespace Endpoint

variable (A : Endpoint e) (B : Endpoint e.opp)

theorem prev_shape (hd : d%2 = 1) {i : ℤ} (hi : i ≠ 0) :
    (A.segment B d i).row.a = (e.alt i).diam ∧ (A.segment B d i).usePrev = true := by
  by_cases hj : i = (d:ℤ)
  · subst i
    rw [finish_site _ _ hd, e.alt_odd hd]
    exact ⟨rfl,rfl⟩
  · rw [segment, ite_eq_right hi, ite_eq_right hj]
    exact ⟨rfl,rfl⟩

theorem next_shape {i : ℤ} (hi : i ≠ (d:ℤ)) :
    (A.segment B d i).row.b = (e.alt i).diam ∧ (A.segment B d i).useNext = true := by
  by_cases hj : i = 0
  · subst i
    rw [start_site, Axis.alt_zero]
    exact ⟨rfl,rfl⟩
  · rw [segment, ite_eq_right hj, ite_eq_right hi]
    exact ⟨rfl,rfl⟩

theorem prev_link (hd : d%2 = 1) (ρ : ℝ) (x : ℤ → E) (i : ℤ) :
    leftLink (A.segment B d) ρ x i = e.impact ρ x i -
      (if i = 0 then A.pt else e.impact ρ x (i-1)) := by
  by_cases hi : i = 0
  · subst i
    simp [leftLink, start_site, Axis.impact, start, chord, pick]
    abel
  · obtain ⟨hb, hc⟩ := A.prev_shape B hd hi
    rw [leftLink, hb, hc, ite_eq_right hi]
    simp only [Axis.impact, e.alt_prev i]
    exact (e.alt i).link _ _ _

theorem next_link (hd : d%2 = 1) (ρ : ℝ) (x : ℤ → E) (i : ℤ) :
    rightLink (A.segment B d) ρ x i = e.impact ρ x i -
      (if i = (d:ℤ) then B.pt else e.impact ρ x (i+1)) := by
  by_cases hi : i = (d:ℤ)
  · subst i
    rw [rightLink, A.finish_site B hd, ite_eq_left rfl]
    simp [Axis.impact, e.alt_odd hd, finish, chord, pick]
    abel
  · obtain ⟨hb, hc⟩ := A.next_shape B hi
    rw [rightLink, hb, hc, ite_eq_right hi]
    simp only [Axis.impact, e.alt_next i]
    exact (e.alt i).link _ _ _

/-- A path of d+1 reflections. This predicate is in terms of the actual
vertex positions. It does not refer to the auxiliary normal equations. -/
def IsPath (ρ : ℝ) (d : ℕ) (P : ℤ → E) : Prop :=
  ∀ i : ℤ, 0 ≤ i → i ≤ d →
    let U := P i - (if i = 0 then A.pt else P (i-1))
    let V := (if i = (d:ℤ) then B.pt else P (i+1)) - P i
    ∃ n : E, ‖n‖ = 1 ∧ P i = (e.alt i).vec + ρ • n ∧
      Real.sqrt 3/2 ≤ ⟪(e.alt i).vec,n⟫_ℝ ∧
      (1:ℝ)/2 ≤ ‖U‖ ∧ (1:ℝ)/2 ≤ ‖V‖ ∧
      (22:ℝ)/25 ≤ ⟪dir U,n⟫_ℝ ∧ bounce (dir U) n = dir V

theorem isPath (hd : d%2 = 1) (hr : |ρ| ≤ (1:ℝ)/1024)
    (hx : Solves (A.segment B d) ρ x) :
    A.IsPath B ρ d (e.impact ρ x) := by
  intro i _ _
  obtain ⟨hl,hu,hi,hb,hlc,hrc⟩ := hx.reflection hr i
  rw [A.prev_link B hd ρ x i] at hl hi hb
  rw [A.next_link B hd ρ x i] at hu hb
  rw [norm_sub_rev] at hu
  have hc : (87:ℝ)/100 ≤ ⟪(e.alt i).vec,x i⟫_ℝ := by
    by_cases h : i = 0
    · have h' : i ≠ (d:ℤ) := by omega
      rw [(A.next_shape B h').1, Axis.dir_diam] at hrc
      exact hrc
    · rw [(A.prev_shape B hd h).1, Axis.dir_diam] at hlc
      exact hlc
  have hs : Real.sqrt 3/2 ≤ (87:ℝ)/100 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  refine ⟨x i, hx.unit hr i, rfl, hs.trans hc, hl, hu, hi, ?_⟩
  exact hb.trans (dir_flip _ _).symm

variable [CompleteSpace E]

/-- Velocity entering the upper cap in the left half-chain. -/
def uLimit (A : Endpoint e) (hr : |ρ| ≤ (1:ℝ)/1024) : E :=
  dir (chord ρ (e.vec - A.pt) (normals A.leftHalf hr 0) 0)

/-- Velocity leaving the lower cap in the right half-chain. -/
def wLimit (B : Endpoint e) (hr : |ρ| ≤ (1:ℝ)/1024) : E :=
  -dir (chord ρ (e.vec - B.pt) (normals B.rightHalf hr 0) 0)

theorem first_velocity (hr : |ρ| ≤ (1:ℝ)/1024)
    (hx : Solves (A.segment B d) ρ x) :
    ‖dir (e.impact ρ x 0 - A.pt) - A.uLimit hr‖ ≤ tail d / 128 := by
  have h : e.impact ρ x 0 - A.pt = chord ρ (e.vec - A.pt) (x 0) 0 := by
    simp [Axis.impact, chord]
    abel
  have hz : ‖(0:E) - 0‖ ≤ tail d := by simp [tail]
  rw [h, uLimit]
  exact chord_dir_dist hr A.length (hx.bound _) (by simp)
    (A.left_decay B hr hx (normals_solve A.leftHalf hr)) hz

theorem last_velocity (hd : d%2 = 1) (hr : |ρ| ≤ (1:ℝ)/1024)
    (hx : Solves (A.segment B d) ρ x) :
    ‖dir (B.pt - e.impact ρ x d) - B.wLimit hr‖ ≤ tail d / 128 := by
  have h : e.impact ρ x d - B.pt = chord ρ (e.opp.vec - B.pt) (x d) 0 := by
    simp [Axis.impact, e.alt_odd hd, chord]
    abel
  have hz : ‖(0:E) - 0‖ ≤ tail d := by simp [tail]
  rw [dir_flip, h, wLimit, neg_sub_neg, norm_sub_rev]
  exact chord_dir_dist hr B.length (hx.bound _) (by simp)
    (A.right_decay B hr hd hx (normals_solve B.rightHalf hr)) hz

/-- Real-domain long path lemma. For m = d+1 the sum of the two errors
is at most 2^(-m), uniformly in both endpoints. -/
theorem long_path (hd : d%2 = 1) (hr : |ρ| ≤ (1:ℝ)/1024) :
    ∃ P : ℤ → E, A.IsPath B ρ d P ∧
      ‖dir (P 0 - A.pt) - A.uLimit hr‖ +
      ‖dir (B.pt - P d) - B.wLimit hr‖ ≤ ((1:ℝ)/2)^(d+1) := by
  have hx := normals_solve (A.segment B d) hr
  refine ⟨e.impact ρ (normals (A.segment B d) hr), A.isPath B hd hr hx, ?_⟩
  have hl := A.first_velocity B hr hx
  have hu := A.last_velocity B hd hr hx
  unfold tail at hl hu
  rw [pow_succ]
  linarith [show 0 ≤ ((1:ℝ)/2)^d by positivity]

end Endpoint

end Billiards.Optics
