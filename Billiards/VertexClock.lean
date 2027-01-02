module

public import Billiards.ComputedSweep
public import Billiards.EntropyFieldNames
public import Billiards.EntropyPhase
public import Billiards.FlightNames
public import Billiards.OpticsField
public import Billiards.OpticsRationalField
public import Billiards.RestartFlowEnergy

@[expose] public section
section





/-!
# Evaluating locally Lipschitz fields without a global size bound

When the exact arguments lie in the optical box, clipping changes neither
one. Only the Lipschitz estimate on the box is needed to transfer the
dyadic evaluation guarantee to named inputs.
-/



noncomputable section
namespace Billiards.Optics.GridField

open Billiards.Effective

theorem estimate_box {G : Pair → Pair → Pair}
    (hc : ∀ x y u v, box x y → box u v →
      ‖G x y - G u v‖ ≤ 20 * (‖x-u‖ + ‖y-v‖))
    {a b : Pair} (inside : box a b) (p q : GridPair) (z : Pair) (n : ℕ)
    (ha : ‖unpack p - a‖ ≤ step (6+n)) (hb : ‖unpack q - b‖ ≤ step (6+n))
    (hz : ‖z - G (unpack (grid centerCode p)) (unpack (grid zeroCode q))‖ ≤ step (6+n)) :
    ‖z - G a b‖ ≤ step n := by
  have h₁ := project_near centers ha
  have h₂ := project_near 0 hb
  have h₀ : ‖b - 0‖ ≤ (1:ℝ)/128 := by rw [sub_zero]; exact inside.2
  rw [project_fixed inside.1, ← unpack_center] at h₁
  rw [project_fixed h₀, ← unpack_zero] at h₂
  have hl := hc _ _ _ _ (grid_box p q) inside
  have hd := (norm_sub_le_norm_sub_add_norm_sub z
    (G (unpack (grid centerCode p)) (unpack (grid zeroCode q))) (G a b)).trans
      (add_le_add hz hl)
  have he : (64:ℝ) * step (6+n) = step n := by
    simpa only [show (2:ℝ)^6 = 64 by norm_num] using lipschitz_budget 6 n
  linarith [step_pos (6+n)]

variable {X : Type} [Primcodable X] {F : X → Pair → Pair → Pair}

/-- The grid algorithm suffices for all named inputs in the closed box. -/
theorem extend_box (h : GridField F)
    (hc : ∀ x a b a' b', box a b → box a' b' →
      ‖F x a b - F x a' b'‖ ≤ 20 * (‖a-a'‖ + ‖b-b'‖))
    {a b : X → Pair} (ha : PairNames a) (hb : PairNames b)
    (hb' : ∀ x, box (a x) (b x)) :
    PairNames (fun x => F x (a x) (b x)) := by
  obtain ⟨P,hp,ep⟩ := h
  obtain ⟨A,hA,eA⟩ := ha.program
  obtain ⟨B,hB,eB⟩ := hb.program
  let m (z : X × ℕ) := 6 + z.2
  let i (z : X × ℕ) := (z.1, m z)
  let d (z : X × ℕ) := ((z.1, grid centerCode (A (i z)), grid zeroCode (B (i z))), m z)
  have hm : Computable m := Primrec.nat_add.to_comp.comp (Computable.const 6) Computable.snd
  have hi : Computable i := Computable.fst.pair hm
  have hd : Computable d :=
    (Computable.fst.pair ((grid_program centerCode (hA.comp hi)).pair
      (grid_program zeroCode (hB.comp hi)))).pair hm
  refine PairNames.of_program (fun z => P (d z)) (hp.comp hd) ?_
  intro x n
  exact estimate_box (hc x) (hb' x) (A (x,6+n)) (B (x,6+n))
    (unpack (P (d (x,n)))) n (eA x (6+n)) (eB x (6+n))
    (ep x _ _ (6+n) (grid_box (A (x,6+n)) (B (x,6+n))))

end Billiards.Optics.GridField
end
end
section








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

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def coords (f : Frame E) (p : E) : Pair := (Flow.X f p, Flow.Y f p)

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
def vertex (f : Frame E) {ρ : ℝ} (hr : |ρ| ≤ (1:ℝ)/1024) (d j : ℕ) (x y : Pair) : Pair :=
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
end
end
section





/-!
# Effective names for the vertices of a mirror chain

At either side the data already contain the coordinates. At intermediate
sites the alternating center and the finitely iterated normal determine
the rational approximation. The index, chain depth and precision may all
vary with the discrete input.
-/



noncomputable section
namespace Billiards.Optics.Rational

open Billiards.Effective

variable {X : Type} [Primcodable X]

theorem site_val (r : ℚ) {d n j : X → ℕ} {a b : X → Vec}
    (hd : Primrec d) (hn : Primrec n) (hj : Primrec j) (ha : VVal a) (hb : VVal b) :
    VVal (fun x ↦ site (d x) r (n x) (a x) (b x) (j x)) := by
  have hleft : VVal (fun x ↦ ((a x).1,(b x).1)) := ⟨ha.1,hb.1⟩
  have hright : VVal (fun x ↦ ((a x).2,(b x).2)) := ⟨ha.2,hb.2⟩
  have rows : Rows (fun x ↦ finitePlan (startChord (a x) (b x))
      (endChord (a x) (b x)) (d x)) r :=
    finite_rows r (ha.start_val hb) (ha.end_val hb) hd
  have index : Primrec (fun x ↦ j x - 1) :=
    Primrec.nat_sub.comp hj (Primrec.const 1)
  have prec : Primrec (fun x ↦ n x + 6) :=
    Primrec.nat_add.comp hn (Primrec.const 6)
  have normal := rows.iterate_val prec index
  have center : VVal (fun x ↦ if (j x - 1) % 2 = 0 then ((0,1) : Vec) else (0,-1)) :=
    VVal.ite (Primrec.eq.comp (Primrec.nat_mod.comp index (Primrec.const 2)) (Primrec.const 0))
      (VVal.const (0,1)) (VVal.const (0,-1))
  have first : PrimrecPred (fun x ↦ j x = 0) := Primrec.eq.comp hj (Primrec.const 0)
  have last : PrimrecPred (fun x ↦ j x = d x + 2) :=
    Primrec.eq.comp hj (Primrec.nat_add.comp hd (Primrec.const 2))
  exact VVal.ite first hleft (VVal.ite last hright
    (center.add (VVal.scale (QVal.const r) normal)))

theorem site_program (r : ℚ) {d j : X → ℕ} (hd : Primrec d) (hj : Primrec j) :
    SweepNames (fun x n a b ↦ site (d x) r n a b (j x)) := by
  let Z := (X × GridPair × GridPair) × ℕ
  have hx : Primrec (fun z : Z ↦ z.1.1) := Primrec.fst.comp Primrec.fst
  have hu : Primrec (fun z : Z ↦ z.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hv : Primrec (fun z : Z ↦ z.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  exact (site_val r (hd.comp hx) Primrec.snd (hj.comp hx)
    (asVec_val hu) (asVec_val hv)).names

end Billiards.Optics.Rational
end
end
section






/-!
# Computing a flight time directly from the two side endpoints

The chain length and the site index may vary independently. The algorithm
uses rational approximations to the normals. No names for the intermediate
vertices and no bound on the branch index are inputs to the clock.
-/


noncomputable section

namespace Billiards.Optics.Rational
open Billiards.Effective
variable {X : Type} [Primcodable X]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (f : Frame E) {r : ℚ} (hr : |(r:ℝ)| ≤ (1:ℝ)/1024)
  {d j : X → ℕ} {a b : X → Pair}

theorem vertex_names (hd : Primrec d) (hj : Primrec j)
    (ha : PairNames a) (hb : PairNames b) (h : ∀ x, box (a x) (b x)) :
    PairNames (fun x ↦ vertex f hr (d x) (j x) (a x) (b x)) := by
  have hg : GridField (fun x ↦ vertex f hr (d x) (j x)) :=
    (site_program r hd hj).grid (fun x ↦ site_error f hr (d x) (j x))
  exact hg.extend_box (fun x ↦ vertex_lip f hr (d x) (j x)) ha hb h

def opticalPath (d : ℕ) (x y : Pair) (h : box x y) (i : ℕ) : E :=
  let p := f.points x y h
  (Entropy.phase p.A p.B (r:ℝ) d (p.chain hr d) (-f.H) i).1

theorem path_names (hd : Primrec d) (ha : PairNames a) (hb : PairNames b)
    (h : ∀ x, box (a x) (b x)) :
    Flow.VertexNames f (fun x ↦ opticalPath f hr (d x) (a x) (b x) (h x)) := by
  have hi : Primrec (fun z : X × ℕ ↦ z.1) := Primrec.fst
  have hj : Primrec (fun z : X × ℕ ↦ z.2) := Primrec.snd
  have hh := vertex_names f hr (hd.comp hi) hj (ha.pull hi.to_comp)
    (hb.pull hi.to_comp) (fun z ↦ h z.1)
  have he (z : X × ℕ) : vertex f hr (d z.1) z.2 (a z.1) (b z.1) =
      coords f (opticalPath f hr (d z.1) (a z.1) (b z.1) (h z.1) z.2) :=
    vertex_in f hr _ _ _ _ (h z.1)
  simp only [he] at hh
  exact ⟨hh.1,hh.2⟩

theorem optical_time (hf : Entropy.Full f) (hd : Primrec d)
    (ha : PairNames a) (hb : PairNames b) (h : ∀ x, box (a x) (b x)) :
    Names (fun x ↦ Flow.duration f (opticalPath f hr (d x) (a x) (b x) (h x)) (d x + 2)) :=
  (path_names f hr hd ha hb h).time hf
    (Primrec.nat_add.to_comp.comp hd.to_comp (Computable.const 2))

theorem at_origin (v : Window) : box v.x₀ v.a := by
  have ht : (0:ℝ) ∈ Set.Icc (-2:ℝ) 2 := by constructor <;> norm_num
  have hx : v.x₀ ∈ Metric.closedBall v.x₀ ((1:ℝ)/256) := by
    rw [Metric.mem_closedBall,dist_self]
    norm_num
  simpa only [Window.height, zero_smul, add_zero] using v.in_box ht hx

theorem window_time (hf : Entropy.Full f) (hd : Primrec d)
    {v : X → Window} (hv : Window.Numerical v) :
    Names (fun x ↦ Flow.duration f
      (opticalPath f hr (d x) (v x).x₀ (v x).a (at_origin (v x))) (d x + 2)) :=
  optical_time f hr hf hd hv.initial hv.offsets (fun x ↦ at_origin (v x))

end Billiards.Optics.Rational
end
end
