module

public import Billiards.OpticsField

@[expose] public section

/-!
# The reference field and its separated side equations

The uniform bounds for the finite fields pass to the semi-infinite
limits. The first limit depends only on the left endpoint and the second
only on the right endpoint. This independence lets us use one solution
of the pair of limit ODEs at two different heights.
-/

noncomputable section

open Filter Topology Set

namespace Billiards.Optics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem Endpoint.ext_pt {e : Axis E} {a b : Endpoint e} (h : a.pt = b.pt) : a = b := by
  cases a with
  | mk a ha ha' =>
    cases b with
    | mk b hb hb' =>
      change a = b at h
      subst b
      rfl

namespace Frame

variable [CompleteSpace E] {f : Frame E} {ρ : ℝ}

namespace Ports

variable (p : Ports f) (hr : |ρ| ≤ (1:ℝ)/1024)

def limits : Pair := (f.slope (p.A.uLimit hr), f.slope (p.B.wLimit hr))

theorem slopes_approx (d : ℕ) (hd : d%2 = 1) :
    ‖p.slopes hr d - p.limits hr‖ ≤ ((1:ℝ)/2)^(d+1) := by
  have hs := p.slopes_decay hr d hd
  change ‖((p.slopes hr d).1 - f.slope (p.A.uLimit hr),
    (p.slopes hr d).2 - f.slope (p.B.wLimit hr))‖ ≤ _
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  apply max_le
  · exact le_trans (le_add_of_nonneg_right (abs_nonneg _)) hs
  · exact le_trans (le_add_of_nonneg_left (abs_nonneg _)) hs

theorem slopes_tendsto :
    Tendsto (fun n : ℕ => p.slopes hr (2*n+1)) atTop (𝓝 (p.limits hr)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hk : Tendsto (fun n : ℕ => 2*n+1+1) atTop atTop :=
    tendsto_atTop_mono (f := fun n : ℕ => n) (fun _ => by omega) tendsto_id
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun n => p.slopes_approx hr (2*n+1) (by omega)) (hp.comp hk)

theorem limits_bound : ‖p.limits hr‖ ≤ 1 :=
  le_of_tendsto' (p.slopes_tendsto hr).norm (fun _ => p.slopes_bound hr _)

theorem limits_lipschitz (q : Ports f) :
    ‖p.limits hr - q.limits hr‖ ≤ 10 * p.A.error q.A p.B q.B :=
  le_of_tendsto' ((p.slopes_tendsto hr).sub (q.slopes_tendsto hr)).norm
    (fun _ => p.slopes_lipschitz hr _ q)

end Ports

variable (f : Frame E) (hr : |ρ| ≤ (1:ℝ)/1024)

def refField := f.field (fun p => p.limits hr)

theorem ref_control : Controlled (f.refField hr) :=
  f.field_control _ (fun p => p.limits_bound hr)
    (fun p q => p.limits_lipschitz hr q)

theorem field_decay (d : ℕ) (hd : d%2 = 1) {x y : Pair} (h : box x y) :
    ‖f.finiteField hr d x y - f.refField hr x y‖ ≤ ((1:ℝ)/2)^(d+1) := by
  rw [finiteField, refField, f.field_in _ h, f.field_in _ h]
  exact (f.points x y h).slopes_approx hr d hd

theorem ref_left {x y u v : Pair} (h : box x y) (k : box u v)
    (hx : x.1 = u.1) (hy : y.1 = v.1) :
    (f.refField hr x y).1 = (f.refField hr u v).1 := by
  have hp : (f.points x y h).A = (f.points u v k).A := by
    apply Endpoint.ext_pt
    change f.coord x.1 y.1 = f.coord u.1 v.1
    rw [hx, hy]
  unfold refField
  rw [f.field_in _ h, f.field_in _ k]
  exact congrArg (fun a => f.slope (Endpoint.uLimit a hr)) hp

theorem ref_right {x y u v : Pair} (h : box x y) (k : box u v)
    (hx : x.2 = u.2) (hy : y.2 = v.2) :
    (f.refField hr x y).2 = (f.refField hr u v).2 := by
  have hp : (f.points x y h).B = (f.points u v k).B := by
    apply Endpoint.ext_pt
    change f.coord x.2 y.2 = f.coord u.2 v.2
    rw [hx, hy]
  unfold refField
  rw [f.field_in _ h, f.field_in _ k]
  exact congrArg (fun b => f.slope (Endpoint.wLimit b hr)) hp

theorem reference_ode (v : Window) :
    ∃ α : ℝ → Pair, v.Solution (f.refField hr) α :=
  v.exists_solution (f.ref_control hr)

end Frame

end Billiards.Optics
