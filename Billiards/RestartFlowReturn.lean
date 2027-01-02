module

public import Billiards.RestartFlowRun
public import Billiards.RestartFlowConstant

/-!
# From an installed collection of polygons to a beam return

All hypotheses concern geometric data. The motion is fixed by the oval,
independently of the matching. Each elapsed time on a coded trajectory
has an actual finite flight history.
-/

@[expose] public section

noncomputable section
namespace Billiards.Flow

open Entropy Optics Coding Restart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {I : Type} {O : Oval E} {f : Frame E} {δ : ℝ} {W : Matching I}

structure Family (O : Oval E) (f : Frame E) (δ : ℝ) (W : Matching I) where
  small : δ ≤ 1/64
  sectionInside : ∀ y ∈ Set.Ioo (-δ) δ, f.coord (1/2) y ∈ interior O.body
  src : ∀ i x, x ∈ Set.Icc (0:ℝ) 1 → (W.src i).point x ∈ Set.Ioo (-δ) δ
  dst : ∀ i x, x ∈ Set.Icc (0:ℝ) 1 → (W.dst i).point x ∈ Set.Ioo (-δ) δ
  n : I → ℕ
  path : I → ℝ → ℕ → E
  polygon : ∀ i x, x ∈ Set.Icc (0:ℝ) 1 →
    Polygon O f (n i) ((W.src i).point x) ((W.dst i).point x) (path i x)
  variation : ∀ i, ∃ L : ℝ, ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ u ∈ Set.Icc (0:ℝ) 1, ∀ j ≤ n i,
    ‖path i x j - path i u j‖ ≤ L * |x-u|

namespace Family

variable (F : Family O f δ W)

def time (i : I) : ℝ := duration f (F.path i 0) (F.n i)

theorem lower (i : I) : 1 ≤ F.time i :=
  (F.polygon i 0 ⟨le_rfl, zero_le_one⟩).duration_bound

theorem constant (i : I) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    duration f (F.path i x) (F.n i) = F.time i := by
  obtain ⟨L, hL⟩ := F.variation i
  exact constant_duration (F.polygon i) hL x hx

theorem through (i : I) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (t : ℝ) (ht : 0 ≤ t) (q : E × E) :
    At O (aim f ((W.src i).point x)) (F.time i + t) q ↔
      At O (aim f ((W.dst i).point x)) t q := by
  rw [← F.constant i x hx]
  exact (F.polygon i x hx).through (F.sectionInside _ (F.src i x hx))
    (F.sectionInside _ (F.dst i x hx)) ht q

theorem observe (i : I) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (t : ℝ) (ht : 0 ≤ t) (hlt : t < F.time i) :
    ∃ p, At O (aim f ((W.src i).point x)) t p ∧
      Sample f δ ((W.src i).point x) ((W.dst i).point x) t p := by
  rw [← F.constant i x hx] at hlt
  exact (F.polygon i x hx).observe (F.sectionInside _ (F.src i x hx))
    (F.sectionInside _ (F.dst i x hx)) F.small (F.dst i x hx) ht hlt

/-- Every ray of the closed source beam, including its two edges, has an
actual flight history all the way to the return time. -/
theorem history (i : I) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (t : ℝ) (ht : 0 ≤ t) (hle : t ≤ F.time i) :
    At O (aim f ((W.src i).point x)) t (motion O t (aim f ((W.src i).point x))) := by
  rcases hle.eq_or_lt with e | lt
  · subst t
    have zero : Clear O (aim f ((W.dst i).point x)) 0 :=
      ⟨le_rfl, fun _ hu hv => (hu.not_ge hv).elim⟩
    have a := (F.through i x hx 0 le_rfl _).mpr (At.free zero)
    rw [add_zero] at a
    rwa [a.value]
  · obtain ⟨p, hp, _⟩ := F.observe i x hx t ht lt
    rwa [hp.value]

/-- This is the beam return for the continuous-time billiard on O. -/
def beamReturn : BeamReturn W (Set.Ioo (-δ) δ) (billiard O f) where
  time := F.time
  bound := 1
  positive := zero_lt_one
  lower := F.lower
  inside := F.src
  zero y _ := billiard_zero O f (launch y)
  returns := by
    intro i x hx t ht
    rw [← F.constant i x hx]
    exact (F.polygon i x hx).returns (F.sectionInside _ (F.src i x hx))
      (F.sectionInside _ (F.dst i x hx)) ht
  first := by
    intro i x hx t ht hlt
    obtain ⟨p, hp, hs⟩ := F.observe i x hx t ht.le hlt
    rw [billiard, embed_launch, hp.value]
    exact fun e => hs.1 ht e.1 e.2
  strip := by
    intro i x hx t ht hlt
    obtain ⟨p, hp, hs⟩ := F.observe i x hx t ht hlt
    rw [billiard, embed_launch, hp.value]
    exact hs.2

variable {Q A : Type} {D : Alphabet A} {label : Q ↪ ℕ} {ρ : ℝ} {hρ : 0 < ρ}
  {blank : A} {T : Table Q A}

/-- On every coded trajectory at every nonnegative time, the total motion
is backed by a finite sequence of strict interior flights and specular
impacts. The arbitrary value outside the domain is never used. -/
theorem coded_motion (G : Family O f δ (matching D label ρ hρ blank T))
    (c : Config Q A) (t : ℝ) (ht : 0 ≤ t) :
    At O (aim f (height D label ρ c)) t (motion O t (aim f (height D label ρ c))) := by
  suffices ∃ p, At O (aim f (height D label ρ c)) t p by
    obtain ⟨p, hp⟩ := this
    rwa [hp.value]
  obtain ⟨n, hn⟩ := exists_nat_gt t
  induction n generalizing t c with
  | zero => norm_num at hn; linarith
  | succ n ih =>
    obtain ⟨x, hx, he, he'⟩ := matched_points D label ρ hρ blank T c
    rw [he]
    by_cases lt : t < G.time (address c)
    · obtain ⟨p, hp, _⟩ := G.observe _ _ hx _ ht lt
      exact ⟨p, hp⟩
    · let u := t - G.time (address c)
      have hu : 0 ≤ u := sub_nonneg.mpr (le_of_not_gt lt)
      have hu' : u < n := by
        rw [Nat.cast_succ] at hn
        unfold u
        linarith [G.lower (address c)]
      obtain ⟨p, hp⟩ := ih (T.step c) u hu hu'
      rw [he'] at hp
      have heq := (G.through _ _ hx _ hu p).mpr hp
      rw [show G.time (address c) + u = t by unfold u; ring] at heq
      exact ⟨p, heq⟩

end Family
end Billiards.Flow
