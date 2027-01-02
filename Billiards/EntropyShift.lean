module

public import Billiards.EntropyChart
public import Billiards.EntropyFlow

/-!
# Normal representatives and the flow along the suspension

Each point has a unique representative in the half-open interval below
the roof. We evaluate the time shift from this representative and use
the extended chart to prove the action law without a case split at hits.
-/

@[expose] public section

noncomputable section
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
    exact congrArg₂ R.chart e.symm (congrArg (· + s) e'.symm)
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
