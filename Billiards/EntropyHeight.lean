module

public import Billiards.EntropyAssembly
public import Billiards.Encoding

/-!
# From the reflection clock and the launch height to uniform block control

When ρ = 2^(-a) and the tape base is 2^b, the two paired intervals have
common tape factor 2^(-b j(k)) and head factors 4^(-j(k)) and 4^(-j(k')).
Their shorter length therefore depends only on the old and new heads.
-/

@[expose] public section

namespace Billiards.Entropy

open Billiards.Restart Billiards.Coding

variable {Q A : Type} {X : Type*} {T : Table Q A} {F : X → X}

/-- Binary order of the shorter paired beam. The tape prefix length uses the old head. -/
def scale (a b : ℕ) (k k' : ℤ) : ℕ :=
  a + b * (idx k + 1) + 2 * (max (idx k) (idx k') + 1)

/-- Two side impacts plus the even number of cap reflections. -/
def clock (a b M : ℕ) (k k' : ℤ) : ℕ := 2 * (M + (scale a b k k') ^ 2) + 2

theorem clock_lower (a b M : ℕ) (k k' : ℤ) : weight k ≤ clock a b M k k' := by
  have h : k.natAbs + 1 ≤ scale a b k k' := by
    unfold scale
    have := abs_le_idx k
    omega
  exact (Nat.pow_le_pow_left h 2).trans (by unfold clock; omega)

def withClock (T : Table Q A) (F : X → X) (a b M : ℕ) (entry : Config Q A → X)
    (next : ∀ c, F^[clock a b M c.head (T.step c).head] (entry c) = entry (T.step c)) :
    ReturnData T F where
  entry := entry
  duration := fun c => clock a b M c.head (T.step c).head
  cost := fun _ => clock_lower _ _ _ _ _
  next := next

namespace ReturnData

variable (D : ReturnData T F)

/-- Synchronization of lengths when the two successive heads coincide. -/
def Synchronized : Prop :=
  ∀ c d, c.head = d.head → (T.step c).head = (T.step d).head → D.duration c = D.duration d

theorem withClock_synchronized (a b M : ℕ) (entry : Config Q A → X)
    (next : ∀ c, F^[clock a b M c.head (T.step c).head] (entry c) = entry (T.step c)) :
    (withClock T F a b M entry next).Synchronized := by
  intro c d h₁ h₂
  simp only [withClock, h₁, h₂]

variable [MetricSpace X]

/-- Geometric endpoint estimate. The same constant works at *all* block lengths. -/
def EndpointBound (e : Config Q A → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ c d, D.duration c = D.duration d → ∀ i < D.duration c,
      dist (F^[i] (D.entry c)) (F^[i] (D.entry d)) ≤
        C * (|e c - e d| + |e (T.step c) - e (T.step d)|)

theorem tail_scale (alphabet : Alphabet A) {ρ ε C : ℝ}
    (hε : 0 < ε) :
    ∃ L : ℕ, 2 * C * ρ * ((alphabet.base : ℝ) ^ (2 * L + 1))⁻¹ < ε := by
  obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt (2 * C * ρ / ε) alphabet.base_gt
  have hbase := alphabet.base_gt
  have pos : 0 < (alphabet.base : ℝ) := by linarith
  refine ⟨L, ?_⟩
  rw [← div_eq_mul_inv, div_lt_iff₀ (by positivity), mul_comm ε]
  exact (div_lt_iff₀ hε).mp
    (hL.trans_le (pow_le_pow_right₀ hbase.le (by omega)))

theorem control_of_height (alphabet : Alphabet A) (label : Q ↪ ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    (sync : D.Synchronized) (bound : D.EndpointBound (height alphabet label ρ)) :
    ∀ ε : ℝ, 0 < ε → ∃ L, D.LocalControl ε L := by
  intro ε hε
  obtain ⟨C, hC, hb⟩ := bound
  obtain ⟨L, hL⟩ := tail_scale (ρ := ρ) (C := C) alphabet hε
  refine ⟨L, ?_⟩
  intro c d h h'
  have equal := sync c d h.head h'.head
  have a := height_tail alphabet label ρ hρ c d L h.state h.head h.tape
  have b := height_tail alphabet label ρ hρ (T.step c) (T.step d) L h'.state h'.head h'.tape
  apply List.forall₂_of_length_eq_of_get
  · rw [D.block_length, D.block_length, equal]
  · intro i hi hj
    have hi' := hi.trans_eq (D.block_length c)
    have hh : dist (F^[i] (D.entry c)) (F^[i] (D.entry d)) < ε := by
      apply (hb c d equal i hi').trans_lt
      apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (add_le_add a b) hC.le)
      linarith only [hL]
    simpa [block, orbitWord] using hh

end ReturnData
end Billiards.Entropy
