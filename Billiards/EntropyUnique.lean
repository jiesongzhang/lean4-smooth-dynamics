module

public import Billiards.OpticsPhysical

/-!
# Uniqueness of the finite polygon

A real chain satisfying the reflection law and the cap incidence bounds
determines the same positions as the fixed-point construction. This lets
us read the endpoint slopes directly from the geometric beam theorem,
which specifies the existence of a polygon but does not retain its
auxiliary normal equations.
-/

@[expose] public section

noncomputable section
namespace Billiards.Entropy

open Billiards.Optics Filter
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ} {d : ℕ} {e : Axis E} {x y : ℤ → E}

theorem dir_unit_mul {n : E} (hn : ‖n‖ = 1) {s : ℝ} (hs : 0 < s) : dir (s • n) = n := by
  rw [dir, norm_smul, Real.norm_eq_abs, abs_of_pos hs, hn, mul_one, inv_smul_smul₀ hs.ne']

theorem recover_normal {u v n : E} (hn : ‖n‖ = 1) (hi : 0 < ⟪u,n⟫_ℝ)
    (hb : bounce u n = v) : n = dir (u - v) := by
  rw [← hb, bounce, sub_sub_cancel, dir_unit_mul hn (by positivity)]

theorem unique_inside {S : ℤ → Site E} (hr : |ρ| ≤ (1:ℝ)/1024)
    (hx : Solves S ρ x) (bound : ∀ i, ‖y i‖ ≤ 1)
    (inner : ∀ i, 0 ≤ i ∧ i ≤ (d : ℤ) → y i = sweep S ρ y i)
    (outer : ∀ i, ¬ (0 ≤ i ∧ i ≤ (d : ℤ)) → y i = x i) : x = y := by
  have close (k : ℕ) (i : ℤ) : ‖x i - y i‖ ≤ tail k := by
    induction k generalizing i with
    | zero =>
      rw [tail, pow_zero, mul_one]
      linarith [norm_sub_le (x i) (y i), hx.bound i, bound i]
    | succ k ih =>
      by_cases h : 0 ≤ i ∧ i ≤ (d : ℤ)
      · rw [hx i, inner i h, tail_next]
        exact sweep_contract hr hx.bound (S := S) (T := S) rfl
          (ih i) (ih (i-1)) (ih (i+1))
      · rw [outer i h, sub_self, norm_zero, tail]
        positivity
  funext i
  have hc : Tendsto (fun _ : ℕ => ‖x i - y i‖) atTop (𝓝 ‖x i - y i‖) :=
    tendsto_const_nhds
  have hz : ‖x i - y i‖ ≤ 0 :=
    le_of_tendsto_of_tendsto' hc tail_tendsto (fun k => close k i)
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hz (norm_nonneg _)))

variable (A : Endpoint e) (B : Endpoint e.opp)

def vertexNormal (P : ℤ → E) (ρ : ℝ) (d : ℕ) (i : ℤ) (n : E) : Prop :=
  let U := P i - (if i = 0 then A.pt else P (i-1))
  let V := (if i = (d:ℤ) then B.pt else P (i+1)) - P i
  ‖n‖ = 1 ∧ P i = (e.alt i).vec + ρ • n ∧ n = dir (dir U - dir V)

theorem extract_normals {P : ℤ → E} (hp : A.IsPath B ρ d P) (x : ℤ → E) :
    ∃ y : ℤ → E, (∀ i, 0 ≤ i ∧ i ≤ (d:ℤ) → vertexNormal A B P ρ d i (y i)) ∧
      (∀ i, ¬ (0 ≤ i ∧ i ≤ (d:ℤ)) → y i = x i) := by
  have get (i : ℤ) : ∃ n : E, (0 ≤ i ∧ i ≤ (d:ℤ) → vertexNormal A B P ρ d i n) ∧
      (¬ (0 ≤ i ∧ i ≤ (d:ℤ)) → n = x i) := by
    by_cases h : 0 ≤ i ∧ i ≤ (d:ℤ)
    · obtain ⟨n, hn, hpos, _, _, _, hi, hb⟩ := hp i h.1 h.2
      exact ⟨n, fun _ => ⟨hn, hpos, recover_normal hn (lt_of_lt_of_le (by norm_num) hi) hb⟩,
        fun hh => (hh h).elim⟩
    · exact ⟨x i, fun hh => (h hh).elim, fun _ => rfl⟩
  choose y hy h' using get
  exact ⟨y, hy, h'⟩

theorem polygon_unique {P : ℤ → E} (hd : d%2 = 1) (hr : |ρ| ≤ (1:ℝ)/1024)
    (hx : Solves (A.segment B d) ρ x) (hp : A.IsPath B ρ d P) :
    ∀ i : ℤ, 0 ≤ i → i ≤ d → P i = e.impact ρ x i := by
  obtain ⟨y, hy, outer⟩ := extract_normals A B hp x
  have bound (i : ℤ) : ‖y i‖ ≤ 1 := by
    by_cases h : 0 ≤ i ∧ i ≤ (d:ℤ)
    · exact (hy i h).1.le
    · rw [outer i h]
      exact hx.bound i
  have point (i : ℤ) (h : 0 ≤ i ∧ i ≤ (d:ℤ)) : e.impact ρ y i = P i :=
    (hy i h).2.1.symm
  have fixed (i : ℤ) (h : 0 ≤ i ∧ i ≤ (d:ℤ)) : y i = sweep (A.segment B d) ρ y i := by
    have left : (if i = 0 then A.pt else e.impact ρ y (i-1)) =
        (if i = 0 then A.pt else P (i-1)) := by
      split
      · rfl
      · exact point _ (by omega)
    have right : (if i = (d:ℤ) then B.pt else e.impact ρ y (i+1)) =
        (if i = (d:ℤ) then B.pt else P (i+1)) := by
      split
      · rfl
      · exact point _ (by omega)
    change y i = dir (dir (leftLink (A.segment B d) ρ y i) +
      dir (rightLink (A.segment B d) ρ y i))
    rw [A.prev_link B hd, A.next_link B hd, left, right, point i h, dir_flip (P i)
      (if i = (d:ℤ) then B.pt else P (i+1)), ← sub_eq_add_neg]
    exact (hy i h).2.2
  have eq := unique_inside hr hx bound fixed outer
  intro i hi hj
  rw [eq]
  exact (point i ⟨hi, hj⟩).symm

theorem endpoint_ext {a b : Endpoint e} (h : a.pt = b.pt) : a = b := by
  cases a
  cases b
  dsimp only at h
  cases h
  rfl

theorem reflected_slopes [CompleteSpace E] {f : Frame E} (p : Frame.Ports f)
    (hd : d%2 = 1) (hr : |ρ| ≤ (1:ℝ)/1024) {s t : ℝ}
    (hp : f.Reflects ρ d p.A.pt p.B.pt s t) :
    s = f.slope (p.u hr d) ∧ t = f.slope (p.w hr d) := by
  obtain ⟨a, b, P, ha, hb, path, h⟩ := hp
  have ea := endpoint_ext ha
  have eb := endpoint_ext hb
  subst a
  subst b
  have pos := polygon_unique p.A p.B hd hr (p.solved hr d) path
  dsimp only at h
  rw [pos 0 le_rfl (by omega), pos d (by omega) le_rfl, ← p.u_eq hr d, ← p.w_eq hr d hd] at h
  obtain ⟨_, _, hu, hw, _, _, hs, ht⟩ := h
  exact ⟨(f.tangent_equation hu s).mp hs, (f.tangent_equation hw t).mp ht⟩

end Billiards.Entropy
