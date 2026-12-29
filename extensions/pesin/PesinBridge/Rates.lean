import RenormalisationCLT.Pesin.Core.LocalUnstable

/-! A strict fast cutoff selects the same local graph at all admissible
rates bracketing the cutoff. The slower block may itself expand. -/

namespace RenormalisationCLT.PesinCore.DominatedSystem

variable {U S : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup S] [NormedSpace ℝ S]

omit [NormedSpace ℝ U] [NormedSpace ℝ S] in
theorem growthBounded_of_le {α β : ℝ} (h : α ≤ β) {z : ℕ → U × S}
    (hz : GrowthBounded β z) : GrowthBounded α z := by
  obtain ⟨C, hC⟩ := hz
  have hc : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  refine ⟨C, fun k => (hC k).trans (mul_le_mul_of_nonneg_left ?_ hc)⟩
  exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg k)))

variable [CompleteSpace U] [CompleteSpace S] {sys : DominatedSystem U S}

/-- Inclusion of the two graphs implies equality because both project
bijectively to the same fast coordinate. -/
theorem graphMap_eq_of_rate_le (r s : sys.Rate) (hrs : r.γ ≤ s.γ) (n : ℤ) :
    graphMap r n = graphMap s n := by
  funext u
  have hm := sys.mem_unstableSet_graph s n u
  obtain ⟨z, hz, ho, hg⟩ := hm
  exact ((sys.mem_unstableSet_iff r n (u, graphMap s n u)).mp
    ⟨z, hz, ho, growthBounded_of_le hrs hg⟩).symm

/-- On the original local maps, an orbit in the chart ball with some rate
strictly above τ characterizes the fast disc. -/
theorem localDisc_iff_strict_rate (r s : sys.Rate) {τ ρ : ℝ}
    (hr : r.γ ≤ τ) (hs : τ < s.γ) (hτ : 0 ≤ τ)
    (f : ℤ → U × S → U × S) (hf : ∀ n p, ‖p‖ ≤ ρ → f n p = sys.F n p)
    (n : ℤ) (p : U × S) :
    p ∈ localDisc r ρ n ↔
      ∃ (γ : ℝ) (z : ℕ → U × S), τ < γ ∧ z 0 = p ∧
        (∀ k : ℕ, f (n - k - 1) (z (k + 1)) = z k) ∧
        (∀ k, ‖z k‖ ≤ ρ) ∧ GrowthBounded γ z := by
  constructor
  · intro hp
    have hp' : p ∈ localDisc s ρ n :=
      ⟨hp.1, hp.2.trans (congrFun (graphMap_eq_of_rate_le r s (hr.trans hs.le) n) p.1)⟩
    obtain ⟨z, hz, ho, hd, he⟩ := local_unstable s (hτ.trans hs.le) f hf n hp'
    refine ⟨s.γ, z, hs, hz, ho, fun k => ?_, ‖p‖, fun k => ?_⟩
    · exact (norm_eq_of_mem_localDisc (hd k)).le.trans (hd k).1
    · exact (he k).trans_eq (mul_comm _ _)
  · rintro ⟨γ, z, hγ, rfl, ho, hb, hg⟩
    exact mem_localDisc_of_orbit r f hf ho hb (growthBounded_of_le (hr.trans hγ.le) hg)

end RenormalisationCLT.PesinCore.DominatedSystem
