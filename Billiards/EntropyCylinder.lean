module

public import Billiards.EntropyInverse

/-!
# A metric model of the suspension

Use two scalar coordinates w = u(1-u), uw, and two vector coordinates
(1-u)x + u F(x), wx, where u runs from zero to one during one flight.
The two faces glue as required. At interior points w is positive, hence
the coordinates recover both u and x. This realizes the quotient in a
normed space without assuming a metrization theorem for suspensions.
-/

@[expose] public section

noncomputable section
namespace Billiards.Entropy

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

structure FlightBase (F : X → X) (K : Set X) where
  compact : IsCompact K
  invariant : Set.MapsTo F K K
  continuous : ContinuousOn F K
  back : InverseOn F K
  roof : X → ℝ
  roof_cont : ContinuousOn roof K
  lo : ∀ x ∈ K, (1:ℝ)/2 ≤ roof x
  hi : ∀ x ∈ K, roof x ≤ 4

abbrev Ambient (X : Type*) := ℝ × ℝ × X × X

def cylinder (F : X → X) (x : X) (u : ℝ) : Ambient X :=
  let w := u * (1-u)
  (w, w*u, (1-u) • x + u • F x, w • x)

theorem cylinder_inj {F : X → X} {x y : X} {u v : ℝ}
    (hu : u ∈ Set.Ico (0:ℝ) 1) (hv : v ∈ Set.Ico (0:ℝ) 1)
    (he : cylinder F x u = cylinder F y v) : x = y ∧ u = v := by
  simp only [cylinder, Prod.mk.injEq] at he
  obtain ⟨hw, htime, hpos, hx⟩ := he
  rcases hu.1.eq_or_lt with hz | hp
  · have zero : v = 0 := by
      rw [← hz, zero_mul] at hw
      exact (mul_eq_zero.mp hw.symm).resolve_right (sub_pos.mpr hv.2).ne'
    rw [← hz, zero] at hpos
    exact ⟨by simpa using hpos, hz.symm.trans zero.symm⟩
  · have nw : u * (1-u) ≠ 0 := (mul_pos hp (sub_pos.mpr hu.2)).ne'
    rw [← hw] at htime hx
    refine ⟨?_, mul_left_cancel₀ nw htime⟩
    have eq := congrArg (fun z : X => (u*(1-u))⁻¹ • z) hx
    simpa only [inv_smul_smul₀ nw] using eq

namespace FlightBase

variable {F : X → X} {K : Set X} (R : FlightBase F K) {x y : X} {s t : ℝ}

omit [NormedSpace ℝ X] in
theorem positive (hx : x ∈ K) : 0 < R.roof x := lt_of_lt_of_le (by norm_num) (R.lo x hx)

def wrap (x : X) (t : ℝ) := cylinder F x (t / R.roof x)

@[simp] theorem start (x : X) : R.wrap x 0 = (0,0,x,0) := by simp [wrap, cylinder]

theorem glue (hx : x ∈ K) : R.wrap x (R.roof x) = R.wrap (F x) 0 := by
  simp [wrap, (R.positive hx).ne', cylinder]

theorem wrap_injective (hx : x ∈ K) (hy : y ∈ K)
    (hs : s ∈ Set.Ico 0 (R.roof x)) (ht : t ∈ Set.Ico 0 (R.roof y))
    (he : R.wrap x s = R.wrap y t) : x = y ∧ s = t := by
  have small {z : X} (hz : z ∈ K) {u : ℝ} (hu : u ∈ Set.Ico 0 (R.roof z)) :
      u / R.roof z ∈ Set.Ico 0 (1:ℝ) :=
    ⟨div_nonneg hu.1 (R.positive hz).le, (div_lt_one (R.positive hz)).mpr hu.2⟩
  obtain ⟨rfl, eq⟩ := cylinder_inj (small hx hs) (small hy ht) he
  have nz := (R.positive hx).ne'
  exact ⟨rfl, mul_right_cancel₀ nz ((div_eq_div_iff nz nz).mp eq)⟩

theorem cont_wrap {Z : Type*} [TopologicalSpace Z] {A : Set Z}
    {p : Z → X} {v : Z → ℝ} (hp : ContinuousOn p A)
    (hm : Set.MapsTo p A K) (hv : ContinuousOn v A) :
    ContinuousOn (fun z => R.wrap (p z) (v z)) A := by
  have hu := hv.div (R.roof_cont.comp hp hm) (fun _ hz => (R.positive (hm hz)).ne')
  have h' : ContinuousOn (fun z => 1 - v z / R.roof (p z)) A := continuousOn_const.sub hu
  have hw := hu.mul h'
  exact hw.prodMk ((hw.mul hu).prodMk
    (((h'.smul hp).add (hu.smul (R.continuous.comp hp hm))).prodMk (hw.smul hp)))

end FlightBase
end Billiards.Entropy
