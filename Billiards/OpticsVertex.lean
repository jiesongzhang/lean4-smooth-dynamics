module

public import Billiards.OpticsRationalField
public import Billiards.EntropyPhase
public import Billiards.RestartFlowEnergy

@[expose] public section

/-!
# Effective collision coordinates

The same rational fixed-point sweep estimates each cap vertex, uniformly
in the size of the block and in the collision index. The two side vertices
are obtained directly from the supplied data.
-/

open scoped InnerProductSpace

namespace Billiards.Optics.Rational

/-- Executable approximation of a collision site in the frame coordinates. -/
def site (d : ℕ) (r : ℚ) (n : ℕ) (x y : Vec) (j : ℕ) : Vec :=
  if j = 0 then (x.1,y.1)
  else if j = d+2 then (x.2,y.2)
  else (if (j-1)%2 = 0 then ((0,1) : Vec) else (0,-1)) +
    r • approximate (finitePlan (startChord x y) (endChord x y) d) r n ↑(j-1)


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def coords (f : Frame E) (p : E) : Pair := (Flow.X f p, Flow.Y f p)

theorem coords_value (f : Frame E) (x : Vec) : coords f (value f x) = pair x := by
  simp only [coords,value,pair,Flow.X_coord,Flow.Y_coord]

theorem coords_diff (f : Frame E) (p q : E) : ‖coords f p - coords f q‖ ≤ ‖p-q‖ := by
  have h (u : E) (hu : ‖u‖ = 1) : |⟪p,u⟫_ℝ - ⟪q,u⟫_ℝ| ≤ ‖p-q‖ := by
    rw [← inner_sub_left]
    simpa only [hu,mul_one] using abs_real_inner_le_norm (p-q) u
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le (h _ f.h_unit) (h _ f.v_unit)

theorem center_value (f : Frame E) (k : ℕ) :
    value f (if k%2 = 0 then ((0,1) : Vec) else (0,-1)) =
      (f.vertical.alt (k:ℤ)).vec := by
  by_cases h : k%2 = 0
  · have hh : (k:ℤ)%2 = 0 := by omega
    rw [Axis.alt,ite_eq_left hh,ite_eq_left h]
    simp [value,Frame.coord,Frame.vertical]
  · have hh : (k:ℤ)%2 ≠ 0 := by omega
    rw [Axis.alt,ite_eq_right hh,ite_eq_right h,Axis.opp_vec]
    simp [value,Frame.coord,Frame.vertical]

variable [CompleteSpace E]

/-- Real collision coordinates, extended by zero outside the endpoint box. -/
noncomputable def vertex (f : Frame E) {ρ : ℝ} (hr : |ρ| ≤ (1:ℝ)/1024) (d j : ℕ) (x y : Pair) : Pair :=
  f.field (fun p => coords f (Entropy.phase p.A p.B ρ d (p.chain hr d) (-f.H) j).1) x y

theorem vertex_in (f : Frame E) {ρ : ℝ} (hr : |ρ| ≤ (1:ℝ)/1024) (d j : ℕ)
    (x y : Pair) (h : box x y) :
    vertex f hr d j x y = coords f (Entropy.phase (f.points x y h).A (f.points x y h).B
      ρ d ((f.points x y h).chain hr d) (-f.H) j).1 := by
  rw [vertex,f.field_in _ h]

theorem vertex_lip (f : Frame E) {ρ : ℝ} (hr : |ρ| ≤ (1:ℝ)/1024) (d j : ℕ)
    (x y u v : Pair) (h : box x y) (k : box u v) :
    ‖vertex f hr d j x y - vertex f hr d j u v‖ ≤ 20 * (‖x-u‖ + ‖y-v‖) := by
  let p := f.points x y h
  let q := f.points u v k
  have hs := Entropy.phase_stability p.A q.A p.B q.B hr (p.solved hr d) (q.solved hr d) (-f.H) j
  rw [Prod.dist_eq,max_le_iff] at hs
  have ht := hs.1
  rw [dist_eq_norm] at ht
  rw [vertex_in f hr d j x y h,vertex_in f hr d j u v k]
  refine (coords_diff _ _ _).trans (ht.trans ?_)
  have he : p.A.error q.A p.B q.B ≤ 2 * (‖x-u‖ + ‖y-v‖) := f.points_diff h k
  linarith [norm_nonneg (x-u),norm_nonneg (y-v)]

theorem site_error (f : Frame E) {r : ℚ} (hr : |(r:ℝ)| ≤ (1:ℝ)/1024) (d j : ℕ)
    (x y : Vec) (h : box (pair x) (pair y)) (n : ℕ) :
    ‖vertex f hr d j (pair x) (pair y) - pair (site d r n x y j)‖ ≤ precision n := by
  let p := ports f x y h
  let S := finitePlan (startChord x y) (endChord x y) d
  rw [vertex_in f hr d j _ _ h,← coords_value f (site d r n x y j)]
  refine (coords_diff _ _ _).trans ?_
  change ‖(Entropy.phase p.A p.B (r:ℝ) d (p.chain hr d) (-f.H) j).1 -
    value f (site d r n x y j)‖ ≤ precision n
  rw [Entropy.phase,site]
  by_cases hj : j = 0
  · rw [ite_eq_left hj,ite_eq_left hj]
    change ‖f.coord (x.1:ℝ) (y.1:ℝ) - f.coord (x.1:ℝ) (y.1:ℝ)‖ ≤ precision n
    rw [sub_self,norm_zero]
    exact (precision_pos n).le
  rw [ite_eq_right hj,ite_eq_right hj]
  by_cases hk : j = d+2
  · rw [ite_eq_left hk,ite_eq_left hk]
    change ‖f.coord (x.2:ℝ) (y.2:ℝ) - f.coord (x.2:ℝ) (y.2:ℝ)‖ ≤ precision n
    rw [sub_self,norm_zero]
    exact (precision_pos n).le
  rw [ite_eq_right hk,ite_eq_right hk]
  change ‖f.vertical.impact (r:ℝ) (p.chain hr d) ↑(j-1) -
    value f ((if (j-1)%2 = 0 then ((0,1) : Vec) else (0,-1)) +
      r • approximate S r n ↑(j-1))‖ ≤ precision n
  rw [Axis.impact,value_add,center_value,value_mul,add_sub_add_left_eq_sub,← smul_sub,
    norm_smul,Real.norm_eq_abs]
  have he : ‖p.chain hr d ↑(j-1) - value f (approximate S r n ↑(j-1))‖ ≤ precision n :=
    approximate_error (finite_rep f h d) hr n _
  exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith : |(r:ℝ)| ≤ 1)).trans he

end Billiards.Optics.Rational
