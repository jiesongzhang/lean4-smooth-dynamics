import PesinBridge.LocalInverse

/-!
# Bi-Lipschitz neighborhoods of a local diffeomorphism

The source and target can both be shrunk to prescribed neighborhoods. In
particular, local identities of leaf parameters may be imposed on the source.
-/

open Filter Topology Set
open scoped NNReal

namespace SmoothDynamics.Pesin

variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {β : ℝ} {g : U → V}

/-- Restrict a local diffeomorphism to a bi-Lipschitz bijection between open
neighborhoods contained in the given sets. -/
theorem LocalDiffeoAtZero.bilipschitz (h : LocalDiffeoAtZero β g)
    {s₀ : Set U} {t₀ : Set V} (hs₀ : s₀ ∈ 𝓝 (0 : U)) (ht₀ : t₀ ∈ 𝓝 (0 : V)) :
    ∃ s ∈ 𝓝 (0 : U), ∃ t ∈ 𝓝 (0 : V), s ⊆ s₀ ∧ t ⊆ t₀ ∧ IsOpen s ∧ IsOpen t ∧
      BijOn g s t ∧ ∃ K : ℝ≥0, LipschitzOnWith K g s ∧ AntilipschitzWith K (s.domRestrict g) := by
  obtain ⟨e, rfl, hsrc, h0, he, _, hi, _⟩ := h
  obtain ⟨K, a, ha, hK⟩ := he.exists_lipschitzOnWith
  obtain ⟨L, b, hb, hL⟩ := hi.exists_lipschitzOnWith
  have ht : t₀ ∩ b ∈ 𝓝 (e 0) := by rw [h0]; exact inter_mem ht₀ hb
  have hnb := inter_mem (inter_mem hs₀ ha)
    (inter_mem (e.open_source.mem_nhds hsrc) (he.continuousAt ht))
  obtain ⟨s, hs, ho, hz⟩ := mem_nhds_iff.mp hnb
  have hsub : s ⊆ e.source := fun _ hx => (hs hx).2.1
  have himg : e '' s ⊆ t₀ ∩ b := image_subset_iff.mpr fun _ hx => (hs hx).2.2
  have hot := e.isOpen_image_of_subset_source ho hsub
  refine ⟨s, ho.mem_nhds hz, e '' s, hot.mem_nhds ⟨0, hz, h0⟩,
    fun _ hx => (hs hx).1.1, fun _ hy => (himg hy).1, ho, hot,
    (e.injOn.mono hsub).bijOn_image, max K L, ?_, ?_⟩
  · exact fun _ hx _ hy => (hK.weaken (le_max_left K L)) (hs hx).1.2 (hs hy).1.2
  · intro x y
    have hx : e x ∈ b := (hs x.property).2.2.2
    have hy : e y ∈ b := (hs y.property).2.2.2
    have hbnd := (hL.weaken (le_max_right K L)) hx hy
    rw [e.left_inv (hsub x.property), e.left_inv (hsub y.property)] at hbnd
    exact hbnd

end SmoothDynamics.Pesin
