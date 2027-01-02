module

public import Billiards.EntropyInverse
public import Billiards.EntropyFlow
public import Billiards.EntropyMatching

@[expose] public section

noncomputable section

-- FilePart_Cylinder
/-!
# A metric model of the suspension

Use two scalar coordinates w = u(1-u), uw, and two vector coordinates
(1-u)x + u F(x), wx, where u runs from zero to one during one flight.
The two faces glue as required. At interior points w is positive, hence
the coordinates recover both u and x. This realizes the quotient in a
normed space without assuming a metrization theorem for suspensions.
-/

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

-- FilePart_Walk
/-! # Continuous finite evaluation across collisions

A finite walk branches at the first flight time. Both formulas agree at
the branch point. A uniform lower bound on flight times makes a fixed
number of recursive calls sufficient on any bounded time interval.
-/

namespace Billiards.Entropy.FlightBase

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {F : X → X} {K : Set X} (R : FlightBase F K) {x : X} {t : ℝ}

def walk : ℕ → X → ℝ → Ambient X
  | 0, x, t => R.wrap x t
  | n+1, x, t =>
    if t ≤ R.roof x then R.wrap x t else walk n (F x) (t - R.roof x)

theorem walk_begin (n : ℕ) (h : t ≤ R.roof x) : R.walk n x t = R.wrap x t := by
  cases n with
  | zero => rfl
  | succ n => rw [walk, ite_eq_left h]

theorem walk_next (n : ℕ) (hx : x ∈ K) (h : R.roof x ≤ t) :
    R.walk (n+1) x t = R.walk n (F x) (t - R.roof x) := by
  rw [walk]
  split
  · have eq : t = R.roof x := by linarith
    rw [eq, sub_self, R.glue hx, R.walk_begin n (R.positive (R.invariant hx)).le]
  · rfl

theorem walk_stable (hx : x ∈ K) (n m : ℕ) (hn : 2*t ≤ n) (hle : n ≤ m) :
    R.walk n x t = R.walk m x t := by
  induction n generalizing x t m with
  | zero =>
    exact (R.walk_begin m (by push_cast at hn; linarith [R.lo x hx])).symm
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [walk, walk]
      split
      · rfl
      · exact ih (R.invariant hx) m (by push_cast at hn; linarith [R.lo x hx]) (by omega)

def forward (x : X) (t : ℝ) := R.walk ⌈2*t⌉₊ x t

theorem forward_at (hx : x ∈ K) (n : ℕ) (ht : 2*t ≤ n) :
    R.forward x t = R.walk n x t :=
  R.walk_stable hx _ n (Nat.le_ceil _) (Nat.ceil_le.mpr ht)

theorem forward_begin (h : t ≤ R.roof x) : R.forward x t = R.wrap x t :=
  R.walk_begin _ h

theorem forward_next (hx : x ∈ K) (t : ℝ) (ht : 0 ≤ t) :
    R.forward x (R.roof x + t) = R.forward (F x) t := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * (R.roof x + t))
  rw [R.forward_at hx (n+1) (by push_cast; linarith),
    R.walk_next n hx (by linarith), add_sub_cancel_left,
    R.forward_at (R.invariant hx) n (by linarith [R.lo x hx])]

variable {Z : Type*} [TopologicalSpace Z] {A : Set Z}

omit [NormedSpace ℝ X] in
theorem continuousOn_if {u v : Z → ℝ} {f g : Z → Ambient X}
    (hu : ContinuousOn u A) (hv : ContinuousOn v A)
    (hf : ContinuousOn f A) (hg : ContinuousOn g A)
    (he : ∀ z ∈ A, u z = v z → f z = g z) :
    ContinuousOn (fun z => if u z ≤ v z then f z else g z) A := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact hf.domRestrict.if_le hg.domRestrict hu.domRestrict hv.domRestrict
    (fun z hz => he z.val z.property hz)

theorem cont_walk {p : Z → X} {v : Z → ℝ} (hp : ContinuousOn p A)
    (hm : Set.MapsTo p A K) (hv : ContinuousOn v A) (n : ℕ) :
    ContinuousOn (fun z => R.walk n (p z) (v z)) A := by
  induction n generalizing p v with
  | zero => exact R.cont_wrap hp hm hv
  | succ n ih =>
    have hr := R.roof_cont.comp hp hm
    have hf := R.continuous.comp hp hm
    have hn := ih hf (R.invariant.comp hm) (hv.sub hr)
    simp only [walk]
    apply continuousOn_if hv hr (R.cont_wrap hp hm hv) hn
    intro z hz he
    simp only [Function.comp_apply] at he ⊢
    rw [he, sub_self, R.glue (hm hz), R.walk_begin n (R.positive (R.invariant (hm hz))).le]

theorem cont_forward {p : Z → X} {v : Z → ℝ} (hp : ContinuousOn p A)
    (hm : Set.MapsTo p A K) (hv : ContinuousOn v A) {M : ℝ} (hM : ∀ z ∈ A, v z ≤ M) :
    ContinuousOn (fun z => R.forward (p z) (v z)) A := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2*M)
  exact (R.cont_walk hp hm hv n).congr
    (fun z hz => R.forward_at (hm hz) n (by linarith [hM z hz]))

end Billiards.Entropy.FlightBase

-- FilePart_Chart
/-!
# A chart extending through the two faces of the suspension

Start sufficiently many collisions in the past that the requested time
is nonnegative. Moving the start even farther into the past has no effect.
On each bounded strip the same integer suffices for all starting phases.
-/

namespace Billiards.Entropy.FlightBase

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {F : X → X} {K : Set X} (R : FlightBase F K) {x : X} {t : ℝ}

def past : ℕ → X → ℝ
  | 0, _ => 0
  | n+1, x => past n x + R.roof (R.back.inverse^[n+1] x)

theorem past_bounds (hx : x ∈ K) (n : ℕ) :
    (n : ℝ) / 2 ≤ R.past n x ∧ R.past n x ≤ 4 * n := by
  induction n with
  | zero => simp [past]
  | succ n ih =>
    have hk := R.back.maps.iterate (n+1) hx
    rw [past, Nat.cast_succ]
    constructor <;> linarith [R.lo _ hk, R.hi _ hk]

theorem past_shift (hx : x ∈ K) (n : ℕ) :
    R.past (n+1) (F x) = R.roof x + R.past n x := by
  induction n with
  | zero => simp [past, R.back.left x hx]
  | succ n ih =>
    rw [past, ih, Function.iterate_succ_apply, R.back.left x hx, past, add_assoc]

theorem past_cont (n : ℕ) : ContinuousOn (R.past n) K := by
  induction n with
  | zero => exact continuousOn_const
  | succ n ih =>
    exact ih.add (R.roof_cont.comp (R.back.continuous.iterate R.back.maps (n+1))
      (R.back.maps.iterate (n+1)))

def curve (n : ℕ) (x : X) (t : ℝ) : Ambient X :=
  R.forward (R.back.inverse^[n] x) (R.past n x + t)

theorem curve_step (hx : x ∈ K) (n : ℕ) (ht : 0 ≤ R.past n x + t) :
    R.curve (n+1) x t = R.curve n x t := by
  rw [curve, curve, past, add_comm (R.past n x), add_assoc,
    R.forward_next (R.back.maps.iterate (n+1) hx) _ ht,
    Function.iterate_succ_apply', R.back.right _ (R.back.maps.iterate n hx)]

theorem curve_eq (hx : x ∈ K) (n m : ℕ) (ht : -2*t ≤ n) (hn : n ≤ m) :
    R.curve m x t = R.curve n x t := by
  induction m, hn using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    have h : (n:ℝ) ≤ m := by exact_mod_cast hm
    rw [R.curve_step hx m (by linarith [(R.past_bounds hx m).1]), ih]

def chart (x : X) (t : ℝ) := R.curve ⌈-2*t⌉₊ x t

theorem chart_at (hx : x ∈ K) (n : ℕ) (ht : -2*t ≤ n) :
    R.chart x t = R.curve n x t :=
  (R.curve_eq hx ⌈-2*t⌉₊ n (Nat.le_ceil _) (Nat.ceil_le.mpr ht)).symm

theorem chart_wrap (hx : x ∈ K) (ht : t ∈ Set.Icc 0 (R.roof x)) :
    R.chart x t = R.wrap x t := by
  rw [R.chart_at hx 0 (by push_cast; linarith [ht.1]), curve, past, zero_add,
    Function.iterate_zero_apply, R.forward_begin ht.2]

theorem chart_glue (hx : x ∈ K) (t : ℝ) :
    R.chart x (R.roof x + t) = R.chart (F x) t := by
  obtain ⟨n, hn⟩ := exists_nat_gt (-2*t)
  rw [R.chart_at hx n (by linarith [R.lo _ hx]),
    R.chart_at (R.invariant hx) (n+1) (by push_cast; linarith), curve, curve,
    R.past_shift hx, Function.iterate_succ_apply, R.back.left x hx]
  congr 1
  ring

theorem chart_back (hx : x ∈ K) (t : ℝ) (n : ℕ) :
    R.chart x t = R.chart (R.back.inverse^[n] x) (R.past n x + t) := by
  induction n with
  | zero => simp [past]
  | succ n ih =>
    rw [past, add_comm (R.past n x), add_assoc, R.chart_glue (R.back.maps.iterate (n+1) hx),
      Function.iterate_succ_apply', R.back.right _ (R.back.maps.iterate n hx)]
    exact ih

theorem cont_chart {Z : Type*} [TopologicalSpace Z] {A : Set Z}
    {p : Z → X} {v : Z → ℝ} (hp : ContinuousOn p A)
    (hm : Set.MapsTo p A K) (hv : ContinuousOn v A)
    {a b : ℝ} (bounded : ∀ z ∈ A, v z ∈ Set.Icc a b) :
    ContinuousOn (fun z => R.chart (p z) (v z)) A := by
  obtain ⟨n, hn⟩ := exists_nat_gt (-2*a)
  have h₁ := (R.back.continuous.iterate R.back.maps n).comp hp hm
  have h₂ := (((R.past_cont n).comp hp hm).add hv)
  have high : ∀ z ∈ A, R.past n (p z) + v z ≤ 4 * n + b :=
    fun z hz => add_le_add (R.past_bounds (hm hz) n).2 (bounded z hz).2
  have h := R.cont_forward h₁ ((R.back.maps.iterate n).comp hm) h₂ high
  exact h.congr (fun z hz => R.chart_at (hm hz) n (by linarith [(bounded z hz).1]))

end Billiards.Entropy.FlightBase

-- FilePart_Shift
/-!
# Normal representatives and the flow along the suspension

Each point has a unique representative in the half-open interval below
the roof. We evaluate the time shift from this representative and use
the extended chart to prove the action law without a case split at hits.
-/

namespace Billiards.Entropy.FlightBase

open scoped Classical

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {F : X → X} {K : Set X} (R : FlightBase F K) {x : X} {t : ℝ}

theorem reduce_nonneg (hx : x ∈ K) (ht : 0 ≤ t) (n : ℕ) (hn : 2*t < n) :
    ∃ y ∈ K, ∃ u ∈ Set.Ico 0 (R.roof y),
      ∀ s : ℝ, R.chart x (t + s) = R.chart y (u + s) := by
  induction n generalizing x t with
  | zero => push_cast at hn; linarith
  | succ n ih =>
    by_cases h : t < R.roof x
    · exact ⟨x, hx, t, ⟨ht, h⟩, fun _ => rfl⟩
    have lo : 0 ≤ t - R.roof x := by linarith
    obtain ⟨y, hy, u, hu, eq⟩ := ih (R.invariant hx) lo
      (by push_cast at hn; linarith [R.lo _ hx])
    refine ⟨y, hy, u, hu, fun s => ?_⟩
    rw [← eq s, ← R.chart_glue hx, show R.roof x + (t - R.roof x + s) = t + s by ring]

theorem reduce (hx : x ∈ K) (t : ℝ) :
    ∃ y ∈ K, ∃ u ∈ Set.Ico 0 (R.roof y),
      R.chart x t = R.wrap y u ∧ ∀ s : ℝ, R.chart x (t+s) = R.chart y (u+s) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (-2*t)
  have low : 0 ≤ R.past n x + t := by linarith [(R.past_bounds hx n).1]
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * (R.past n x + t))
  obtain ⟨y, hy, u, hu, eq⟩ := R.reduce_nonneg (R.back.maps.iterate n hx) low m hm
  have shift (s : ℝ) : R.chart x (t+s) = R.chart y (u+s) := by
    rw [R.chart_back hx _ n, ← add_assoc, eq]
  refine ⟨y, hy, u, hu, ?_, shift⟩
  have h := shift 0
  rwa [add_zero, add_zero, R.chart_wrap hy ⟨hu.1, hu.2.le⟩] at h

def normalized (z : Ambient X) : Prop :=
  ∃ x ∈ K, ∃ t ∈ Set.Ico 0 (R.roof x), z = R.wrap x t

/-- The extension is fixed outside the suspension, and is used only there
to define a total function on the ambient vector space. -/
def shift (s : ℝ) (z : Ambient X) : Ambient X :=
  if h : R.normalized z then R.chart h.choose (h.choose_spec.2.choose + s) else z

theorem shift_wrap (hx : x ∈ K) (ht : t ∈ Set.Ico 0 (R.roof x)) (s : ℝ) :
    R.shift s (R.wrap x t) = R.chart x (t+s) := by
  have hh : R.normalized (R.wrap x t) := ⟨x, hx, t, ht, rfl⟩
  unfold shift
  split
  · rename_i h
    have eq := h.choose_spec.2.choose_spec
    obtain ⟨e, e'⟩ := R.wrap_injective hx h.choose_spec.1 ht eq.1 eq.2
    rw [← e, ← e']
  · contradiction

theorem shift_chart (hx : x ∈ K) (t s : ℝ) :
    R.shift s (R.chart x t) = R.chart x (t+s) := by
  obtain ⟨y, hy, u, hu, he, eq⟩ := R.reduce hx t
  rw [he, R.shift_wrap hy hu, eq]

/-- A suspension with the given flight times and a globally defined chart. -/
def asRoof : RoofData F K (R.shift 1) where
  invariant := R.invariant
  roof := R.roof
  lower := 1/2
  upper := 4
  positive := by norm_num
  lo := R.lo
  hi := R.hi
  chart := R.chart
  step _ hx t := R.shift_chart hx t 1
  glue _ hx := R.chart_glue hx
  time_cont := R.roof_cont
  chart_cont := R.cont_chart continuous_fst.continuousOn
    (fun _ hz => hz.1) continuous_snd.continuousOn (a := -1) (b := 4+1) (fun _ hz => hz.2)

def band := R.asRoof.region

theorem compact_band : IsCompact R.band := R.asRoof.compact_region R.compact

theorem shift_mem (s : ℝ) {z : Ambient X} (hz : z ∈ R.band) : R.shift s z ∈ R.band := by
  obtain ⟨x, hx, t, _, rfl⟩ := hz
  change R.shift s (R.chart x t) ∈ R.band
  rw [R.shift_chart hx]
  obtain ⟨y, hy, u, hu, he, _⟩ := R.reduce hx (t+s)
  exact ⟨y, hy, u, ⟨hu.1, hu.2.le⟩, he.trans (R.chart_wrap hy ⟨hu.1, hu.2.le⟩).symm⟩

theorem shift_entropy (hne : K.Nonempty) (H : CubeBound F K) :
    Dynamics.coverEntropy (R.shift 1) R.band = 0 :=
  R.asRoof.zero_entropy R.compact hne H

end Billiards.Entropy.FlightBase

-- FilePart_Action
/-! # The continuous real flow on the compact metric suspension -/

namespace Billiards.Entropy

open scoped Topology

theorem SmallRates.restrict {Y : Type*} [MetricSpace Y] {T : Y → Y} {S : Set Y}
    (H : SmallRates T S) {g : S → S} (step : ∀ z : S, (g z).val = T z.val) :
    SmallRates g Set.univ := by
  have it (n : ℕ) (z : S) : (g^[n] z).val = T^[n] z.val := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', step, ih]
  intro ε hε r hr
  obtain ⟨n, b, hn, ⟨tag, near⟩, small⟩ := H ε hε r hr
  refine ⟨n, b, hn, ⟨fun z => tag z.val, ?_⟩, small⟩
  intro z w eq i hi
  change dist (g^[i] z.val).val (g^[i] w.val).val < ε
  rw [it, it]
  exact near _ _ eq i hi

namespace FlightBase

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {F : X → X} {K : Set X} (R : FlightBase F K)

def patch : Set (X × ℝ) := {z | z.1 ∈ K ∧ z.2 ∈ Set.Icc 0 (R.roof z.1)}

theorem compact_patch : IsCompact R.patch := by
  let A := K ×ˢ Set.Icc (0:ℝ) 4
  have ha : IsCompact A := R.compact.prod isCompact_Icc
  have hc : ContinuousOn (fun z : X × ℝ => R.roof z.1) A :=
    R.roof_cont.comp continuous_fst.continuousOn (fun _ hz => hz.1)
  have eq : R.patch = {z ∈ A | z.2 ≤ R.roof z.1} := by
    ext z
    exact ⟨fun hz => ⟨⟨hz.1, hz.2.1, hz.2.2.trans (R.hi _ hz.1)⟩, hz.2.2⟩,
      fun hz => ⟨hz.1.1, hz.1.2.1, hz.2⟩⟩
  rw [eq]
  exact ha.of_isClosed_subset (ha.isClosed.isClosed_le continuous_snd.continuousOn hc)
    (fun _ hz => hz.1)

theorem chart_image : (fun z : X × ℝ => R.chart z.1 z.2) '' R.patch = R.band := by
  ext z
  constructor
  · rintro ⟨⟨x,t⟩, h, rfl⟩
    exact ⟨x, h.1, t, h.2, rfl⟩
  · rintro ⟨x, hx, t, ht, rfl⟩
    exact ⟨(x,t), ⟨hx, ht⟩, rfl⟩

theorem shift_strip (M : ℝ) :
    ContinuousOn (fun z : ℝ × Ambient X => R.shift z.1 z.2)
      (Set.Icc (-M) M ×ˢ R.band) := by
  let A := Set.Icc (-M) M ×ˢ R.patch
  let p := fun z : ℝ × X × ℝ => z.2.1
  let t := fun z : ℝ × X × ℝ => z.2.2
  let q := fun z : ℝ × X × ℝ => (z.1, R.chart (p z) (t z))
  have image : q '' A = Set.Icc (-M) M ×ˢ R.band := by
    rw [← R.chart_image]
    ext z
    constructor
    · rintro ⟨⟨s, x, u⟩, hz, rfl⟩
      exact ⟨hz.1, (x,u), hz.2, rfl⟩
    · rintro ⟨hs, ⟨x,u⟩, hu, he⟩
      exact ⟨(z.1,x,u), ⟨hs, hu⟩, Prod.ext rfl he⟩
  have ca : IsCompact A := isCompact_Icc.prod R.compact_patch
  have cp : ContinuousOn p A := (continuous_fst.comp continuous_snd).continuousOn
  have ct : ContinuousOn t A := (continuous_snd.comp continuous_snd).continuousOn
  have hm : Set.MapsTo p A K := fun _ hz => hz.2.1
  have bound (z) (hz : z ∈ A) : t z ∈ Set.Icc (0:ℝ) 4 :=
    ⟨hz.2.2.1, hz.2.2.2.trans (R.hi _ (hm hz))⟩
  have cq : ContinuousOn q A :=
    continuous_fst.continuousOn.prodMk (R.cont_chart cp hm ct bound)
  rw [← image]
  apply continuousOn_compact_image ca cq
  have bounds (z) (hz : z ∈ A) : t z + z.1 ∈ Set.Icc (-M) (4+M) :=
    ⟨hz.1.1.trans (le_add_of_nonneg_left (bound z hz).1), add_le_add (bound z hz).2 hz.1.2⟩
  exact (R.cont_chart cp hm (ct.add continuous_fst.continuousOn) bounds).congr
    (fun z hz => R.shift_chart (hm hz) (t z) z.1)

theorem shift_continuous :
    Continuous (fun z : ℝ × R.band => R.shift z.1 z.2.val) := by
  rw [continuous_iff_continuousAt]
  intro w
  let M := |w.1| + 1
  have inside : w.1 ∈ Set.Ioo (-M) M := by
    unfold M
    exact ⟨by linarith [neg_le_abs w.1], by linarith [le_abs_self w.1]⟩
  let A := {z : ℝ × R.band | z.1 ∈ Set.Icc (-M) M}
  have ha : A ∈ 𝓝 w := continuous_fst.continuousAt.preimage_mem_nhds
    (Icc_mem_nhds inside.1 inside.2)
  have hc : Continuous (fun z : ℝ × R.band => (z.1, z.2.val)) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hm : Set.MapsTo (fun z : ℝ × R.band => (z.1,z.2.val)) A (Set.Icc (-M) M ×ˢ R.band) :=
    fun z hz => ⟨hz, z.2.property⟩
  exact ((R.shift_strip M).comp hc.continuousOn hm).continuousAt ha

/-- The flow takes values in the compact metric suspension itself. -/
def flow : Flow ℝ R.band where
  toFun s z := ⟨R.shift s z.val, R.shift_mem s z.property⟩
  cont' := R.shift_continuous.subtype_mk _
  map_add' s t z := by
    apply Subtype.ext
    change R.shift (s+t) z.val = R.shift s (R.shift t z.val)
    obtain ⟨z, x, hx, u, _, rfl⟩ := z
    change R.shift (s+t) (R.chart x u) = R.shift s (R.shift t (R.chart x u))
    rw [R.shift_chart hx, R.shift_chart hx, R.shift_chart hx, add_assoc, add_comm t s]
  map_zero' z := by
    apply Subtype.ext
    change R.shift 0 z.val = z.val
    obtain ⟨z, x, hx, u, _, rfl⟩ := z
    change R.shift 0 (R.chart x u) = R.chart x u
    rw [R.shift_chart hx, add_zero]

theorem flow_entropy (hne : K.Nonempty) (H : CubeBound F K) :
    Dynamics.coverEntropy (R.flow 1) Set.univ = 0 := by
  have rates := R.asRoof.small_rates R.compact hne H
  have rel : ∀ z : R.band, (R.flow 1 z).val = R.shift 1 z.val := fun _ => rfl
  obtain ⟨z, hz⟩ := R.asRoof.nonempty hne
  exact (rates.restrict rel).zero_entropy ⟨⟨z,hz⟩, Set.mem_univ _⟩ (fun _ _ => Set.mem_univ _)

end FlightBase
end Billiards.Entropy

-- FilePart_Suspended
/-!
# The canonical suspension of the closed collision set

Use the geometric flight time as roof. The compact metric suspension
carries a continuous real flow, its section is a copy of the collision
set, and the first return is the collision map.
-/

namespace Billiards.Entropy

namespace FlightBase

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {F : X → X} {K : Set X} (R : FlightBase F K)

/-- Initial phase, with elapsed flight time zero. -/
def basePoint (x : K) : R.band :=
  ⟨R.chart x.val 0, x.val, x.property, 0, ⟨le_rfl, (R.positive x.property).le⟩, rfl⟩

theorem basePoint_val (x : K) : (R.basePoint x).val = (0,0,x.val,0) := by
  change R.chart x.val 0 = _
  rw [R.chart_wrap x.property ⟨le_rfl, (R.positive x.property).le⟩, R.start]

theorem base_injective : Function.Injective R.basePoint := by
  intro x y h
  have eq := congrArg Subtype.val h
  rw [R.basePoint_val, R.basePoint_val] at eq
  exact Subtype.ext (congrArg (fun z : Ambient X => z.2.2.1) eq)

theorem base_continuous : Continuous R.basePoint := by
  have h : Continuous (fun x : K => (R.basePoint x).val) := by
    simp only [R.basePoint_val]
    fun_prop
  exact h.subtype_mk _

theorem flow_base (x : K) (t : ℝ) :
    (R.flow t (R.basePoint x)).val = R.chart x.val t := by
  change R.shift t (R.chart x.val 0) = _
  rw [R.shift_chart x.property, zero_add]

theorem first_return (x : K) :
    R.flow (R.roof x.val) (R.basePoint x) = R.basePoint ⟨F x.val, R.invariant x.property⟩ ∧
      ∀ t : ℝ, 0 < t → t < R.roof x.val → R.flow t (R.basePoint x) ∉ Set.range R.basePoint := by
  constructor
  · apply Subtype.ext
    rw [R.flow_base]
    change R.chart x.val (R.roof x.val) = R.chart (F x.val) 0
    simpa only [add_zero] using R.chart_glue x.property 0
  · rintro t ht h ⟨y, eq⟩
    have hit := congrArg Subtype.val eq.symm
    rw [R.flow_base, R.chart_wrap x.property ⟨ht.le, h.le⟩] at hit
    change R.wrap x.val t = R.chart y.val 0 at hit
    rw [R.chart_wrap y.property ⟨le_rfl, (R.positive y.property).le⟩] at hit
    have tie := R.wrap_injective x.property y.property ⟨ht.le, h⟩
      ⟨le_rfl, R.positive y.property⟩ hit
    exact ht.ne' tie.2

theorem every_phase (z : R.band) :
    ∃ x : K, ∃ t ∈ Set.Ico 0 (R.roof x.val), R.flow t (R.basePoint x) = z := by
  obtain ⟨z, y, hy, u, _, rfl⟩ := z
  obtain ⟨x, hx, t, ht, he, _⟩ := R.reduce hy u
  refine ⟨⟨x,hx⟩, t, ht, Subtype.ext ?_⟩
  rw [R.flow_base]
  change R.chart x t = R.chart y u
  rw [R.chart_wrap hx ⟨ht.1, ht.2.le⟩, he]

end FlightBase

namespace BeamChain

open Billiards.Restart Billiards.Optics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
  {Q A : Type} {T : Table Q A} {δ : ℝ} {blank : A} {f : Frame E}
  (S : BeamChain T δ blank f) {O : Oval E}

/-- The base map, roof and inverse needed for the genuine suspension. -/
def suspended (H : Installed S.sides O) (routing : S.Routing) :
    FlightBase O.collision (closure S.visited) := by
  have h := routing.mirrors H
  have k := (S.realization h.traces).compact
  have sub := h.subset_phases
  have hc := h.continuous
  have hb := S.chord_bounds h.traces hc
  have he := (S.data h.traces).invariant_both k hc
  rw [coded_eq H routing] at k sub hc hb he
  exact ⟨k, Set.mapsTo_iff_image_subset.mpr he.le, hc,
    inverseOfCompact k hc he (O.injective.mono sub),
    flightTime O.collision, flight_cont hc, fun x hx => (hb x hx).1, fun x hx => (hb x hx).2⟩

end BeamChain
end Billiards.Entropy
