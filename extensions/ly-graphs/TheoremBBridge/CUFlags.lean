import Mathlib.Analysis.Asymptotics.Arith
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The canonical lines of a strictly ordered triple

The norms of iterated images give a sequence of seminorms on a fixed
three-dimensional fiber. For a vector v, the vectors growing as o(v)
form a subspace. A strictly ordered triple forces the two nontrivial
such subspaces to have dimensions one and two. Thus the flags are
independent of the triple. Opposite time directions recover each line.
-/

open Filter Module Asymptotics

namespace LedrappierYoung.StrongArc

noncomputable section

structure FiberGrowth (V : Type) [AddCommGroup V] [Module ℝ V] where
  g : V → ℕ → ℝ
  nonneg : ∀ v n, 0 ≤ g v n
  zero : g 0 = fun _ => 0
  add : ∀ u v n, g (u + v) n ≤ g u n + g v n
  scale : ∀ (a : ℝ) v n, g (a • v) n = ‖a‖ * g v n

namespace FiberGrowth

variable {V : Type} [AddCommGroup V] [Module ℝ V] (F : FiberGrowth V)

theorem add_control (u v : V) :
    F.g (u + v) =O[atTop] (fun n => F.g u n + F.g v n) := by
  refine IsBigO.of_bound' (.of_forall fun n => ?_)
  rw [Real.norm_of_nonneg (F.nonneg _ _),Real.norm_of_nonneg
    (add_nonneg (F.nonneg _ _) (F.nonneg _ _))]
  exact F.add _ _ _

theorem scale_control (a : ℝ) (v : V) : F.g (a • v) =O[atTop] F.g v := by
  refine IsBigO.of_bound ‖a‖ (.of_forall fun n => ?_)
  rw [Real.norm_of_nonneg (F.nonneg _ _),Real.norm_of_nonneg (F.nonneg _ _),F.scale]

def slow (v : V) : Submodule ℝ V where
  carrier := {u | F.g u =o[atTop] F.g v}
  zero_mem' := by
    change F.g 0 =o[atTop] F.g v
    rw [F.zero]
    exact isLittleO_zero _ _
  add_mem' := fun {u w} hu hw =>
    (F.add_control u w).trans_isLittleO (IsLittleO.add hu hw)
  smul_mem' := fun a u hu => (F.scale_control a u).trans_isLittleO hu

def bounded (v : V) : Submodule ℝ V where
  carrier := {u | F.g u =O[atTop] F.g v}
  zero_mem' := (show F.g 0 =o[atTop] F.g v from (F.slow v).zero_mem).isBigO
  add_mem' := fun {u w} hu hw => (F.add_control u w).trans (IsBigO.add hu hw)
  smul_mem' := fun a u hu => (F.scale_control a u).trans hu

structure Ordered (u v w : V) : Prop where
  left : F.g u =o[atTop] F.g v
  right : F.g v =o[atTop] F.g w
  pos₀ : ∀ n, 0 < F.g u n
  pos₁ : ∀ n, 0 < F.g v n
  pos₂ : ∀ n, 0 < F.g w n

theorem not_slow {u : V} (hu : ∀ n, 0 < F.g u n) : u ∉ F.slow u := by
  intro h
  change F.g u =o[atTop] F.g u at h
  obtain ⟨n,hn⟩ := (h.def (by norm_num : (0:ℝ) < 1/2)).exists
  rw [Real.norm_of_nonneg (F.nonneg _ _)] at hn
  linarith [hu n]

theorem strict {u : V} (hu : ∀ n, 0 < F.g u n) : F.slow u < F.bounded u := by
  refine lt_of_le_not_ge (fun _ h => IsLittleO.isBigO h) fun h => ?_
  exact F.not_slow hu (h (show u ∈ F.bounded u from isBigO_refl _ _))

theorem bounded_slow {u v : V} (hu : F.g u =o[atTop] F.g v) :
    F.bounded u ≤ F.slow v := fun _ h => IsBigO.trans_isLittleO h hu

theorem nonzero {u : V} (h : ∀ n, 0 < F.g u n) : u ≠ 0 := by
  rintro rfl
  have h₀ := h 0
  rw [F.zero] at h₀
  exact lt_irrefl _ h₀

namespace Ordered

variable {F} {u v w u' v' w' : V} [FiniteDimensional ℝ V]

/-- A strictly ordered triple leaves room for no additional jumps. -/
theorem ranks (H : F.Ordered u v w) (hd : finrank ℝ V = 3) :
    finrank ℝ (F.slow v) = 1 ∧ finrank ℝ (F.bounded v) = 2 ∧
    finrank ℝ (F.slow w) = 2 ∧ finrank ℝ (F.bounded w) = 3 := by
  have h₀ := Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem _ _).mpr
    (show u ∈ F.slow v from H.left))
  rw [finrank_span_singleton (F.nonzero H.pos₀)] at h₀
  have h₁ := Submodule.finrank_lt_finrank_of_lt (F.strict H.pos₁)
  have h₂ := Submodule.finrank_mono (F.bounded_slow H.right)
  have h₃ := Submodule.finrank_lt_finrank_of_lt (F.strict H.pos₂)
  have h₄ := (F.bounded w).finrank_le
  omega

theorem flag (H : F.Ordered u v w) (hd : finrank ℝ V = 3) :
    ℝ ∙ u = F.slow v ∧ F.bounded v = F.slow w ∧ F.bounded w = ⊤ := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := H.ranks hd
  refine ⟨Submodule.eq_of_le_of_finrank_eq
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (show u ∈ F.slow v from H.left)) ?_,
    Submodule.eq_of_le_of_finrank_eq (F.bounded_slow H.right) (h₁.trans h₂.symm),
    Submodule.eq_of_le_of_finrank_eq le_top ?_⟩
  · rw [finrank_span_singleton (F.nonzero H.pos₀),h₀]
  rw [finrank_top,hd,h₃]

theorem middle_slow (H : F.Ordered u v w) (K : F.Ordered u' v' w')
    (hd : finrank ℝ V = 3) : v' ∈ F.slow w := by
  have hb : w' ∈ F.bounded w := by rw [(H.flag hd).2.2]; exact Submodule.mem_top
  exact K.right.trans_isBigO hb

theorem slowest (H : F.Ordered u v w) (K : F.Ordered u' v' w')
    (hd : finrank ℝ V = 3) : ℝ ∙ u' = ℝ ∙ u := by
  obtain ⟨hu,hv,_⟩ := H.flag hd
  have hm := H.middle_slow K hd
  rw [← hv] at hm
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rw [hu]
    exact (Submodule.span_singleton_le_iff_mem _ _).mpr
      (show u' ∈ F.slow v from K.left.trans_isBigO hm)
  rw [finrank_span_singleton (F.nonzero K.pos₀),finrank_span_singleton (F.nonzero H.pos₀)]

theorem middle {G : FiberGrowth V} (H : F.Ordered u v w) (I : G.Ordered w v u)
    (hd : finrank ℝ V = 3) : ℝ ∙ v = F.slow w ⊓ G.slow u := by
  have hle : ℝ ∙ v ≤ F.slow w ⊓ G.slow u :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr ⟨H.right,I.right⟩
  have hlt : F.slow w ⊓ G.slow u < F.slow w := by
    refine lt_of_le_not_ge inf_le_left fun h => ?_
    exact G.not_slow I.pos₂ (h (show u ∈ F.slow w from H.left.trans H.right)).2
  apply Submodule.eq_of_le_of_finrank_le hle
  have h := Submodule.finrank_lt_finrank_of_lt hlt
  rw [(H.ranks hd).2.2.1] at h
  rw [finrank_span_singleton (F.nonzero H.pos₁)]
  omega

theorem unique {G : FiberGrowth V} (H : F.Ordered u v w) (I : G.Ordered w v u)
    (K : F.Ordered u' v' w') (J : G.Ordered w' v' u') (hd : finrank ℝ V = 3) :
    ℝ ∙ u' = ℝ ∙ u ∧ ℝ ∙ v' = ℝ ∙ v ∧ ℝ ∙ w' = ℝ ∙ w := by
  refine ⟨H.slowest K hd,Submodule.eq_of_le_of_finrank_eq ?_ ?_,I.slowest J hd⟩
  · rw [H.middle I hd]
    exact (Submodule.span_singleton_le_iff_mem _ _).mpr ⟨H.middle_slow K hd,I.middle_slow J hd⟩
  rw [finrank_span_singleton (F.nonzero K.pos₁),finrank_span_singleton (F.nonzero H.pos₁)]

end Ordered
end FiberGrowth
end
end LedrappierYoung.StrongArc
