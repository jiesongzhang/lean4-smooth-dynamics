import TheoremBBridge.BowenGeometry
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Passing the nonuniform orbit criterion to iterates

For a fixed sampling period, uniform continuity controls the omitted
times. All four scales restrict to the corresponding subsequence. The
criterion on a conull set passes to powers without assuming invariance
under the original map.
-/

open Filter Metric Set MeasureTheory
open SmoothDynamics.GrowthTransport
open scoped Topology

namespace InvariantGraphs.Bowen

variable {X : Type} {k : ℕ} {a b ε : ℝ}

/-- The equivalence induced by taking k steps. -/
def iterate (T : X ≃ X) (k : ℕ) : X ≃ X :=
  ⟨T^[k], T.symm^[k],
    (show Function.LeftInverse T.symm T from T.symm_apply_apply).iterate k,
    (show Function.LeftInverse T T.symm from T.apply_symm_apply).iterate k⟩

private theorem rate_mul {u : ℕ → ℝ} (hu : HasRate u (-a)) (hk : 0 < k) :
    HasRate (fun n => u (k * n)) (-(k * a)) := by
  have ht : Tendsto (fun n : ℕ => k * n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hk) tendsto_id
  rw [← mul_neg]
  apply ProductGeometry.rate_subseq hu ht
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Nat.cast_mul, mul_div_cancel_right₀ _ (Nat.cast_pos.mpr hn).ne']

variable [MetricSpace X] {f : X → X} {T : X ≃ X} {S : Set X} {x : X}

theorem Inner.iterate (h : Inner f S x a) (hk : 0 < k) :
    Inner (f^[k]) S x (k * a) := by
  obtain ⟨r, hr, hinc⟩ := h
  refine ⟨_, rate_mul hr hk, ?_⟩
  have ht : Tendsto (fun n : ℕ => k * n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hk) tendsto_id
  filter_upwards [ht.eventually hinc] with n hn
  intro y hy hd i hi
  rw [← Function.iterate_mul]
  exact hn y hy hd (k * i) (Nat.mul_le_mul_left k hi)

variable [CompactSpace X]

private theorem fill (hf : Continuous f) (hε : 0 < ε) (hk : 0 < k) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, ∀ x y : X,
      (∀ i ≤ n, dist (f^[k]^[i] x) (f^[k]^[i] y) < δ) →
      ∀ i ≤ k*n, dist (f^[i] x) (f^[i] y) < ε := by
  have h : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i ∈ Finset.range k, ∀ x y : X,
      dist x y < r → dist (f^[i] x) (f^[i] y) < ε := by
    refine (eventually_all_finset _).mpr fun i _ => ?_
    obtain ⟨u, hu, hstep⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous (hf.iterate i)) ε hε
    filter_upwards [Ioo_mem_nhdsGT hu] with r hr
    exact fun _ _ hxy => hstep (hxy.trans hr.2)
  obtain ⟨δ, hδ, hh⟩ := ((show ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r from self_mem_nhdsWithin).and h).exists
  refine ⟨δ, hδ, fun n x y hc i hi => ?_⟩
  have hid : i / k ≤ n := (Nat.div_le_div_right hi).trans_eq (Nat.mul_div_cancel_left n hk)
  have hw := hh _ (Finset.mem_range.mpr (Nat.mod_lt i hk)) _ _ (hc (i / k) hid)
  rwa [← Function.iterate_mul, ← Function.iterate_add_apply, ← Function.iterate_add_apply,
    Nat.mod_add_div] at hw

/-- Passing to k-step dynamics multiplies both geometric rates by k. -/
theorem Bounds.power [MeasurableSpace X] {μ : Measure X} (H : Bounds μ T S a b ε)
    (ht : Continuous T) (hi : Continuous T.symm) (hk : 0 < k) :
    ∃ δ : ℝ, Bounds μ (iterate T k) S (k * a) (k * b) δ := by
  obtain ⟨r, hr, h₁⟩ := fill ht H.scale hk
  obtain ⟨s, hs, h₂⟩ := fill hi H.scale hk
  refine ⟨min r s, mul_pos (Nat.cast_pos.mpr hk) H.pos,
    mul_pos (Nat.cast_pos.mpr hk) H.inv_pos, lt_min hr hs, H.full,
    H.forward.mono fun _ h => h.iterate hk, H.backward.mono fun _ h => h.iterate hk, ?_⟩
  filter_upwards [H.diameter] with x hx
  obtain ⟨u, v, hu, hv, N, hN⟩ := hx
  refine ⟨_, _, rate_mul hu hk, rate_mul hv hk, N, fun n hn m hm y hy hf hb => ?_⟩
  apply hN (k*n) (hn.trans (Nat.le_mul_of_pos_left _ hk))
    (k*m) (hm.trans (Nat.le_mul_of_pos_left _ hk)) y hy
  · exact h₁ _ _ _ fun i h => (hf i h).trans_le (min_le_left _ _)
  · exact h₂ _ _ _ fun i h => (hb i h).trans_le (min_le_right _ _)

end InvariantGraphs.Bowen
