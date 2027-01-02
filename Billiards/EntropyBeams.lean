module

public import Billiards.EntropyScale
public import Billiards.EntropySmooth
public import Billiards.OpticsBeam

/-! # The chain prescribed by a matched pair of intervals

Starting from two C¹ endpoint curves and a configuration, we choose the
beams by the finite address, the length by the smaller width, and the
intermediate vertices by the cap fixed point. This determines a list of
phases without using the ambient billiard map. The only orbit hypothesis
is then local: each successive arrow, including the horizontal return,
is realized by the map.
-/

@[expose] public section

noncomputable section
namespace Billiards.Entropy

open Billiards.Coding Billiards.Optics Billiards.Restart

variable {Q A : Type} {blank : A} {δ : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Curves giving the side points at each height, in the neighborhood
where the two cap sites are uniformly transverse. -/
structure SideCurves (f : Frame E) (δ : ℝ) where
  radius : ℝ
  small : |radius| ≤ 1 / 1024
  positive : 0 < δ
  L : ℝ → E
  R : ℝ → E
  left : ContDiffOn ℝ 1 L (Set.Icc (-δ) δ)
  right : ContDiffOn ℝ 1 R (Set.Icc (-δ) δ)
  nearL : ∀ z ∈ Set.Ioo (-δ) δ, ‖L z - -f.H‖ ≤ 1 / 64
  nearR : ∀ z ∈ Set.Ioo (-δ) δ, ‖R z - f.H‖ ≤ 1 / 64

/-- A dyadic machine encoding, reflection offset, and pair of side curves. -/
structure BeamChain (T : Table Q A) (δ : ℝ) (blank : A) (f : Frame E) where
  P : Parameters A Q blank δ
  M : ℕ
  sides : SideCurves f δ

namespace BeamChain

variable {T : Table Q A} {f : Frame E}
  (S : BeamChain T δ blank f) (c : Config Q A)

def beams : Matching (Address Q A) :=
  matching S.P.alphabet S.P.label S.P.scale S.P.pos blank T

def length : ℕ :=
  reflections S.M (S.beams.src (address c)) (S.beams.dst (address c))

theorem length_eq : S.length c = clock S.P.a S.P.b S.M c.head (T.step c).head :=
  matched_reflections S.P.alphabet S.P.label S.P.pos blank T rfl S.P.radix S.M c

theorem length_bound : weight c.head ≤ S.length c ∧
    S.length c ≤ costFactor S.P.a S.P.b S.M * weight c.head :=
  collision_estimate S.P.alphabet S.P.label S.P.pos blank T rfl S.P.radix S.M c

/-- With cap numbering 0 through d, the number of phases is d+3. -/
def d : ℕ := S.length c - 3

theorem length_formula : S.length c = S.d c + 3 ∧ S.d c % 2 = 1 := by
  have h := scale_head S.P.a S.P.b c.head (T.step c).head
  have hs : 0 < scale S.P.a S.P.b c.head (T.step c).head := by omega
  have := pow_pos hs 2
  rw [d, S.length_eq, clock]
  omega

def heightAt := height S.P.alphabet S.P.label S.P.scale c

def port : Frame.Ports f :=
  f.ports (S.sides.L (S.heightAt c)) (S.sides.R (S.heightAt (T.step c)))
    (S.sides.nearL _ (S.P.fits_height c)) (S.sides.nearR _ (S.P.fits_height (T.step c)))

theorem left_norm : ‖(S.port c).A.pt‖ ≤ 2 := by
  have h := norm_sub_le_norm_sub_add_norm_sub (S.port c).A.pt (-f.H) 0
  rw [sub_zero, sub_zero, norm_neg, f.h_unit] at h
  linarith [(S.port c).nearA]

theorem right_norm : ‖(S.port c).B.pt‖ ≤ 2 := by
  have h := norm_sub_le_norm_sub_add_norm_sub (S.port c).B.pt f.H 0
  rw [sub_zero, sub_zero, f.h_unit] at h
  linarith [(S.port c).nearB]

variable [CompleteSpace E]

def normal := (S.port c).chain S.sides.small (S.d c)

def ray := phase (S.port c).A (S.port c).B S.sides.radius (S.d c) (S.normal c) (-f.H)

theorem first : S.ray c 0 = ((S.port c).A.pt, (S.port c).u S.sides.small (S.d c)) := by
  rw [ray, phase, ite_eq_left rfl, (S.port c).u_eq S.sides.small (S.d c),
    (S.port c).A.prev_link (S.port c).B (S.length_formula c).2,
    ite_eq_left rfl]
  rfl

theorem last : S.ray c (S.d c + 2) = ((S.port c).B.pt, -f.H) := by
  simp [ray, phase]

variable {F : E × E → E × E}

/-- Collision law restricted to the arrows of the specified polygons. -/
structure Traces (F : E × E → E × E) : Prop where
  interior : ∀ c i, i < S.d c + 2 → F (S.ray c i) = S.ray c (i+1)
  horizontal : ∀ c, F ((S.port c).B.pt, -f.H) =
    ((S.port (T.step c)).A.pt, (S.port (T.step c)).u S.sides.small (S.d (T.step c)))

variable (hF : S.Traces F)
include hF

theorem follows (i : ℕ) (hi : i < S.length c) : F^[i] (S.ray c 0) = S.ray c i := by
  rw [(S.length_formula c).1] at hi
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    exact hF.interior c i (by omega)

theorem next : F^[S.length c] (S.ray c 0) = S.ray (T.step c) 0 := by
  have len := (S.length_formula c).1
  rw [len, Function.iterate_succ_apply', S.follows c hF _ (by omega), S.last, S.first]
  exact hF.horizontal c

def data : ReturnData T F where
  entry c := S.ray c 0
  duration := S.length
  cost c := (S.length_bound c).1
  next c := S.next c hF

theorem synchronized : (S.data hF).Synchronized := by
  intro c d hc hd
  change S.length c = S.length d
  rw [S.length_eq c, S.length_eq d, hc, hd]

def realization : CapRealization (S.data hF) where
  axis := f.vertical
  radius := S.sides.radius
  small := S.sides.small
  exitVelocity := -f.H
  speed := by rw [norm_neg, f.h_unit]
  left c := (S.port c).A
  right c := (S.port c).B
  left_bound := S.left_norm
  right_bound := S.right_norm
  d := S.d
  length c := (S.length_formula c).1
  normal c := S.normal c
  fixed c := (S.port c).solved S.sides.small (S.d c)
  observe c i hi := S.follows c hF i hi

theorem side_bound : (S.realization hF).SideBound (height S.P.alphabet S.P.label S.P.scale) :=
  (S.realization hF).of_smooth_sides S.P S.sides.positive S.sides.left S.sides.right
    (fun _ => rfl) (fun _ => rfl)

end BeamChain
end Billiards.Entropy
