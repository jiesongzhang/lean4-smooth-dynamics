module

public import Billiards.RestartVertex
public import Billiards.EntropyBox
public import Billiards.FlightNames

/-!
# Computing a flight time directly from the two side endpoints

The chain length and the site index may vary independently. The algorithm
uses rational approximations to the normals. No names for the intermediate
vertices and no bound on the branch index are inputs to the clock.
-/

@[expose] public section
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
