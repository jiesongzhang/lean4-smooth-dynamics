module

public import Billiards.VertexClock
public import Billiards.CountNames

/-!
# The clock of an installed beam family

For a rational cap radius, the two side endpoints at parameter zero
suffice. The hypotheses concern only these endpoints and the discrete
head indices. The number of intermediate bounces is unbounded.
-/

@[expose] public section
noncomputable section

namespace Billiards.Entropy
open Billiards.Optics Billiards.Effective Billiards.Coding Billiards.Restart

variable {X : Type} [Primcodable X]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {δ : ℝ} {f : Frame E} {r : ℚ}

omit [CompleteSpace E] in
private theorem same_ports {u v a b : E}
    {hu : ‖u - -f.H‖ ≤ 1 / 64} {hv : ‖v - f.H‖ ≤ 1 / 64}
    {ha : ‖a - -f.H‖ ≤ 1 / 64} {hb : ‖b - f.H‖ ≤ 1 / 64}
    (h : u = a) (k : v = b) : f.ports u v hu hv = f.ports a b ha hb := by
  subst u
  subst v
  rfl

private theorem same_path {p q : Frame.Ports f} {s t : ℝ}
    {hs : |s| ≤ 1 / 1024} {ht : |t| ≤ 1 / 1024}
    (h : p = q) (k : s = t) (d i : ℕ) :
    (phase p.A p.B s d (p.chain hs d) (-f.H) i).1 =
      (phase q.A q.B t d (q.chain ht d) (-f.H) i).1 := by
  subst p
  subst s
  rfl

theorem beamPath_optical (S : SideCurves f δ) (I J : Beam) (d : ℕ)
    (hi : I.point 0 ∈ Set.Ioo (-δ) δ) (hj : J.point 0 ∈ Set.Ioo (-δ) δ)
    (hr : |(r:ℝ)| ≤ 1 / 1024) (er : S.radius = (r:ℝ))
    {x y : Optics.Pair} (hb : Optics.box x y)
    (hl : S.L (I.point 0) = f.coord x.1 y.1)
    (hu : S.R (J.point 0) = f.coord x.2 y.2) :
    beamPath S d I J 0 = Rational.opticalPath f hr d x y hb := by
  rw [beamPath_eq S d hi hj]
  have e : ports S (I.point 0) (J.point 0) hi hj = f.points x y hb :=
    same_ports (f := f) (hu := S.nearL _ hi) (hv := S.nearR _ hj)
      (ha := f.coord_left hb) (hb := f.coord_right hb) hl hu
  funext i
  exact same_path (hs := S.small) (ht := hr) e er d i

namespace BeamChain
variable {A Q : Type} {blank : A} {T : Table Q A} {O : Oval E}

theorem clock_from_endpoints (S : BeamChain T δ blank f)
    (H : Installed S.sides O) (R : S.Routing) (c : X → Config Q A)
    (h : Computable (fun x ↦ idx (c x).head))
    (h' : Computable (fun x ↦ idx (T.step (c x)).head))
    (er : S.sides.radius = (r:ℝ))
    {a b : X → Optics.Pair} (ha : PairNames a) (hb : PairNames b)
    (inside : ∀ x, Optics.box (a x) (b x))
    (hl : ∀ x, S.sides.L ((S.beams.src (address (c x))).point 0) =
      f.coord (a x).1 (b x).1)
    (hu : ∀ x, S.sides.R ((S.beams.dst (address (c x))).point 0) =
      f.coord (a x).2 (b x).2) :
    Names (fun x ↦ (S.returnFamily H H.height_bound R).time (address (c x))) := by
  have hr : |(r:ℝ)| ≤ 1 / 1024 := by rw [← er]; exact S.sides.small
  have hd : Computable (fun x ↦ S.d (c x)) :=
    Primrec.nat_sub.to_comp.comp (S.computable_length c h h') (Computable.const 3)
  have fst : Computable (fun z : X × ℕ ↦ z.1) := Computable.fst
  have snd : Primrec (fun z : X × ℕ ↦ z.2) := Primrec.snd
  have name := Rational.optical_time f hr H.plane snd (ha.pull fst) (hb.pull fst)
    (fun z ↦ inside z.1)
  have result := name.reindex (Computable.id.pair hd)
  let F := S.returnFamily H H.height_bound R
  have he (x : X) : F.time (address (c x)) =
      Flow.duration f (Rational.opticalPath f hr (S.d (c x)) (a x) (b x) (inside x))
        (S.d (c x) + 2) := by
    have ht : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
    have hp : F.path (address (c x)) 0 =
        Rational.opticalPath f hr (S.d (c x)) (a x) (b x) (inside x) :=
      beamPath_optical S.sides _ _ (S.d (c x))
        (F.src (address (c x)) 0 ht) (F.dst (address (c x)) 0 ht)
        hr er (inside x) (hl x) (hu x)
    exact congrArg (fun p ↦ Flow.duration f p (S.d (c x)+2)) hp
  change Names (fun x ↦ F.time (address (c x)))
  simp only [he]
  exact result

end BeamChain
end Billiards.Entropy
