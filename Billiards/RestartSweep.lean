module

public import Billiards.VectorNames

/-!
# Computing one site of the rational mirror iteration

At sweep t the list records the sites from j - (n-t) to j + (n-t).
Each update deletes the outer two sites. In the old list the new site's
center and two neighbors have indices k+1, k and k+2. The list at the
last sweep consists of the desired entry alone.
-/

@[expose] public section
noncomputable section

namespace Billiards.Optics.Rational

namespace Sweep

abbrev Stage (X : Type) := X × ℕ × List VC

def zeroCode : VC := ((0,0,0),(0,0,0))

theorem zero_value : vec zeroCode = (0 : Vec) := by
  apply Prod.ext <;> norm_num [vec,zeroCode,rat]

variable {X : Type}

def layers (n : X → ℕ) (p : Stage X × ℕ → VC) (x : X) : ℕ → List VC :=
  Nat.rec (motive := fun _ => List VC)
    ((List.range (2 * n x + 1)).map fun _ => zeroCode)
    (fun t l => (List.range (2 * (n x - (t+1)) + 1)).map fun k => p ((x,t,l),k))

def result (n : X → ℕ) (p : Stage X × ℕ → VC) (x : X) : VC :=
  (layers n p x (n x)).getI 0

theorem read_range (N k : ℕ) (f : ℕ → VC) (hk : k < N) :
    ((List.range N).map f).getI k = f k := by
  rw [List.getI_eq_getElem _ (by simpa using hk)]
  simp

def site (j n t k : ℕ) : ℤ := ((j+k : ℕ) : ℤ) - ((n-t : ℕ) : ℤ)

def Good (S : X → ℤ → Data) (r : ℚ) (n j : X → ℕ) (p : Stage X × ℕ → VC) : Prop :=
  ∀ (x : X) (t : ℕ) (l : List VC) (k : ℕ), vec (p ((x,t,l),k)) =
    (S x (site (j x) (n x) (t+1) k)).step (n x) r
      (vec (l.getI (k+1))) (vec (l.getI k)) (vec (l.getI (k+2)))

variable {S : X → ℤ → Data} {r : ℚ} {n j : X → ℕ} {p : Stage X × ℕ → VC}

theorem layers_succ (n : X → ℕ) (p : Stage X × ℕ → VC) (x : X) (t : ℕ) :
    layers n p x (t+1) =
      (List.range (2 * (n x - (t+1)) + 1)).map fun k => p ((x,t,layers n p x t),k) := rfl

theorem Good.layer (hp : Good S r n j p) (x : X) (t : ℕ) (ht : t ≤ n x)
    (k : ℕ) (hk : k < 2 * (n x - t) + 1) :
    vec ((layers n p x t).getI k) =
      iterate (S x) (n x) r t (site (j x) (n x) t k) := by
  revert k
  induction t with
  | zero =>
    intro k hk
    change vec (((List.range (2 * n x + 1)).map fun _ => zeroCode).getI k) = (0 : Vec)
    rw [read_range _ _ _ (by omega : k < 2 * n x + 1)]
    exact zero_value
  | succ t ih =>
    intro k hk
    have ht' : t ≤ n x := by omega
    let i := site (j x) (n x) (t+1) k
    have a : site (j x) (n x) t (k+1) = i := by unfold i site; omega
    have b : site (j x) (n x) t k = i-1 := by unfold i site; omega
    have c : site (j x) (n x) t (k+2) = i+1 := by unfold i site; omega
    rw [layers_succ, read_range _ _ _ hk]
    change vec (p ((x,t,layers n p x t),k)) = _
    rw [hp x t (layers n p x t) k, iterate,
      ih ht' (k+1) (by omega), ih ht' k (by omega), ih ht' (k+2) (by omega),
      a,b,c]

theorem Good.final_value (hp : Good S r n j p) (x : X) :
    vec (result n p x) = iterate (S x) (n x) r (n x) (j x) := by
  have e := hp.layer x (n x) le_rfl 0 (by omega)
  rw [show site (j x) (n x) (n x) 0 = (j x : ℤ) by unfold site; omega] at e
  exact e

variable [Primcodable X]

theorem layers_prim (hn : Primrec n) (hp : Primrec p) :
    Primrec (fun x => layers n p x (n x)) := by
  have init : Primrec (fun x => (List.range (2 * n x + 1)).map (fun _ => zeroCode)) :=
    Primrec.list_map
      (Primrec.list_range.comp (Primrec.succ.comp
        (Primrec.nat_mul.comp (Primrec.const 2) hn)))
      (show Primrec (fun _ : X × ℕ => zeroCode) from Primrec.const _).to₂
  have width : Primrec (fun z : Stage X => 2 * (n z.1 - (z.2.1 + 1)) + 1) :=
    Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec.nat_sub.comp (hn.comp Primrec.fst)
        (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))))
  have update : Primrec₂ (fun x : X => fun z : ℕ × List VC =>
      (List.range (2 * (n x - (z.1+1)) + 1)).map fun k => p ((x,z),k)) :=
    (Primrec.list_map (Primrec.list_range.comp width) hp.to₂).to₂
  exact Primrec.nat_rec' hn init update

theorem result_prim (hn : Primrec n) (hp : Primrec p) :
    Primrec (result n p) :=
  Primrec.list_getI.comp (layers_prim hn hp) (Primrec.const 0)

theorem good_program (h : Rows S r) (hn : Primrec n) (hj : Primrec j) :
    ∃ p : Stage X × ℕ → VC, Primrec p ∧ Good S r n j p := by
  let Y := Stage X × ℕ
  have ha : Primrec (fun y : Y => y.1.1) := Primrec.fst.comp Primrec.fst
  have ht : Primrec (fun y : Y => y.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hl : Primrec (fun y : Y => y.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hi : Primrec (fun y : Y => j y.1.1 + y.2) :=
    Primrec.nat_add.comp (hj.comp ha) Primrec.snd
  have hk : Primrec (fun y : Y => n y.1.1 - (y.1.2.1 + 1)) :=
    Primrec.nat_sub.comp (hn.comp ha) (Primrec.succ.comp ht)
  have u : Primrec (fun y : Y => y.1.2.2.getI (y.2+1)) :=
    Primrec.list_getI.comp hl (Primrec.succ.comp Primrec.snd)
  have v : Primrec (fun y : Y => y.1.2.2.getI y.2) :=
    Primrec.list_getI.comp hl Primrec.snd
  have w : Primrec (fun y : Y => y.1.2.2.getI (y.2+2)) :=
    Primrec.list_getI.comp hl (Primrec.nat_add.comp Primrec.snd (Primrec.const 2))
  obtain ⟨q,hq,eq⟩ := (h ha hi hk (hn.comp ha)
    (VVal.of_code u) (VVal.of_code v) (VVal.of_code w)).pack
  exact ⟨q,hq,fun x t l k => eq ((x,t,l),k)⟩

end Sweep

variable {X : Type} [Primcodable X] {S : X → ℤ → Data} {r : ℚ} {n j : X → ℕ}

/-- A finite primitive-recursive program computes the diagonal iteration
at any nonnegative site, with both precision and site supplied as inputs. -/
theorem Rows.iterate_val (h : Rows S r) (hn : Primrec n) (hj : Primrec j) :
    VVal (fun x => iterate (S x) (n x) r (n x) (j x)) := by
  obtain ⟨p,hp,hg⟩ := Sweep.good_program h hn hj
  have eq : (fun x => vec (Sweep.result n p x)) =
      fun x => iterate (S x) (n x) r (n x) (j x) := funext hg.final_value
  rw [← eq]
  exact VVal.of_code (Sweep.result_prim hn hp)

end Billiards.Optics.Rational
