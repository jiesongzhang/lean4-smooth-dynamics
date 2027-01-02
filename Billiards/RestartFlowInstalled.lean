module

public import Billiards.RestartFlowReturn
public import Billiards.RestartFlowLaw
public import Billiards.RestartFlowWindow
public import Billiards.EntropyPolygon
public import Billiards.EntropyMatching

/-!
# The beam return of an oval with installed side and cap arcs

Point and normal identities on the oval, the local optical equations and
the height margins imply all the return properties for its actual billiard
motion. In particular no extra first-return or time-of-flight assumption
is needed for the machine matching.
-/

@[expose] public section

noncomputable section
namespace Billiards.Entropy

open Coding Optics Restart Billiards.Flow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {δ : ℝ} {f : Frame E} {O : Oval E} {S : SideCurves f δ} {ι : Type}

/-- Extend the parameterized polygons off the parameter interval. Only
their values on the closed unit interval will be used. -/
def beamPath (S : SideCurves f δ) (d : ℕ) (I J : Beam) (x : ℝ) : ℕ → E :=
  if h : I.point x ∈ Set.Ioo (-δ) δ ∧ J.point x ∈ Set.Ioo (-δ) δ then
    positions S d (I.point x) (J.point x) h.1 h.2
  else fun _ => 0

theorem beamPath_eq (S : SideCurves f δ) (d : ℕ) {I J : Beam} {x : ℝ}
    (hx : I.point x ∈ Set.Ioo (-δ) δ) (hx' : J.point x ∈ Set.Ioo (-δ) δ) :
    beamPath S d I J x = positions S d (I.point x) (J.point x) hx hx' := by
  rw [beamPath, dite_eq_left ⟨hx, hx'⟩]

theorem point_gap (I : Beam) (x u : ℝ) :
    |I.point x - I.point u| = I.width * |x-u| := by
  rw [show I.point x - I.point u = I.width * (x-u) by unfold Beam.point; ring,
    abs_mul, abs_of_pos I.pos]

theorem beamPath_variation (S : SideCurves f δ) (d : ℕ) (I J : Beam)
    (hi : ∀ x ∈ Set.Icc (0:ℝ) 1, I.point x ∈ Set.Ioo (-δ) δ)
    (hj : ∀ x ∈ Set.Icc (0:ℝ) 1, J.point x ∈ Set.Ioo (-δ) δ) :
    ∃ L : ℝ, ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ u ∈ Set.Icc (0:ℝ) 1, ∀ j ≤ d+2,
      ‖beamPath S d I J x j - beamPath S d I J u j‖ ≤ L * |x-u| := by
  obtain ⟨A, _, hA⟩ := smooth_lipschitz S.positive S.left
  obtain ⟨B, _, hB⟩ := smooth_lipschitz S.positive S.right
  refine ⟨5 * (A * I.width + B * J.width), fun x hx u hu j _ => ?_⟩
  rw [beamPath_eq S d (hi x hx) (hj x hx), beamPath_eq S d (hi u hu) (hj u hu)]
  have h₁ := hA _ (hi x hx) _ (hi u hu)
  have h₂ := hB _ (hj x hx) _ (hj u hu)
  rw [point_gap] at h₁ h₂
  have h := positions_lipschitz S d _ _ (hi x hx) (hj x hx) (hi u hu) (hj u hu) j
  linarith

def Installed.family (H : Installed S O) (hδ : δ ≤ 1/64) (W : Matching ι) (D : ι → ℕ)
    (hd : ∀ i, D i % 2 = 1)
    (hs : ∀ i x, x ∈ Set.Icc (0:ℝ) 1 → (W.src i).point x ∈ Set.Ioo (-δ) δ)
    (ht : ∀ i x, x ∈ Set.Icc (0:ℝ) 1 → (W.dst i).point x ∈ Set.Ioo (-δ) δ)
    (served : ServedMatching S W D) : Family O f δ W where
  small := hδ
  sectionInside := H.interior
  src := hs
  dst := ht
  n i := D i + 2
  path i := beamPath S (D i) (W.src i) (W.dst i)
  polygon := by
    intro i x hx
    rw [beamPath_eq S _ (hs i x hx) (ht i x hx)]
    exact H.polygon (hd i) (hs i x hx) (ht i x hx) (served i x hx)
  variation i := beamPath_variation S _ _ _ (hs i) (ht i)

omit [CompleteSpace E] in
theorem Full.embed_project (h : Full f) (p : E × E) :
    embed f (project f p) = p := Prod.ext (h p.1).symm (h p.2).symm

namespace BeamChain

variable {Q A : Type} {blank : A} {T : Table Q A} (S : BeamChain T δ blank f)

omit [CompleteSpace E] in
theorem whole_beam (c : Config Q A) (n : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    (beam S.P.alphabet S.P.label S.P.scale S.P.pos c n).point x ∈ Set.Ioo (-δ) δ := by
  rw [beam, Coding.box, Beam.sub_point, Beam.sub_point]
  apply S.P.state_fits c.state
  apply Beam.mem_enlarged
  exact Beam.point_mem _ (Beam.point_unit _ (slot_inside _)
    (Beam.point_unit _ (S.P.alphabet.cylinder_inside _ _) hx))

def returnFamily (H : Installed S.sides O) (hδ : δ ≤ 1/64) (R : S.Routing) :
    Family O f δ S.beams :=
  H.family hδ S.beams (depth S.beams S.M)
    (fun i => by
      have h := (S.length_formula (reprAt blank i)).2
      rwa [S.depth_eq, address_reprAt] at h)
    (fun i x hx => S.whole_beam (reprAt blank i) (idx i.1 + 1) x hx)
    (fun i x hx => S.whole_beam (T.step (reprAt blank i)) (idx i.1 + 1) x hx) R

def beamReturn (H : Installed S.sides O) (hδ : δ ≤ 1/64) (R : S.Routing) :
    BeamReturn S.beams (Set.Ioo (-δ) δ) (billiard O f) :=
  (S.returnFamily H hδ R).beamReturn

theorem coded_motion (H : Installed S.sides O) (hδ : δ ≤ 1/64) (R : S.Routing)
    (c : Config Q A) (t : ℝ) (ht : 0 ≤ t) :
    At O (aim f (S.heightAt c)) t (motion O t (aim f (S.heightAt c))) :=
  Family.coded_motion (S.returnFamily H hδ R) c t ht

/-- In the plane the coordinates retain the complete phase point. -/
theorem coded_history (H : Installed S.sides O) (hδ : δ ≤ 1/64) (R : S.Routing)
    (c : Config Q A) (t : ℝ) (ht : 0 ≤ t) :
    let p := embed f (billiard O f t (launch (S.heightAt c)))
    At O (aim f (S.heightAt c)) t p ∧ p.1 ∈ O.body ∧ ‖p.2‖ = 1 := by
  simp only [billiard, embed_launch, H.plane.embed_project]
  have a := S.coded_motion H hδ R c t ht
  refine ⟨a, a.body (interior_subset (H.interior _ (S.P.fits_height c))), ?_⟩
  exact a.speed.trans ((norm_neg f.H).trans f.h_unit)

/-- The coordinate motion obeys the flow identity on every trajectory
launched from a coded height, including times exactly at a collision. -/
theorem coded_flow (H : Installed S.sides O) (hδ : δ ≤ 1/64) (R : S.Routing)
    (c : Config Q A) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    billiard O f (s+t) (launch (S.heightAt c)) =
      billiard O f t (billiard O f s (launch (S.heightAt c))) := by
  simp only [billiard, embed_launch, H.plane.embed_project]
  rw [(S.coded_motion H hδ R c s hs).shift ht]

end BeamChain
end Billiards.Entropy
