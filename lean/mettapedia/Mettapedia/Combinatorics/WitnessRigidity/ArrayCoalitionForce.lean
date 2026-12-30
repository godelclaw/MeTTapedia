import Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalitionAdvice

/-!
# Two mandatory repeated pairs exhaust a column at residue two
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
open Finset
open scoped Classical

noncomputable section

open TwoFamilies
variable {I : Type} [Fintype I] {V A B : Finset (Finset I)}
variable {i x y : I} {d : ℕ} {u : Bool}


structure Tight (V : Finset (Finset I)) (d : ℕ) : Prop where
  cover : CoverTwo V
  rows : ∀ T ∈ V, T.card = 4
  size : Fintype.card I+1 = 3*d
  bound : 4*V.card ≤ Fintype.card I*d

theorem Tight.degree (h : Tight V d) (i : I) : (column V i).card = d := by
  have hh := budget h.cover (by decide : 2 ≤ 4) fun T ht => (h.rows T ht).le
  have hu := hh.each i
  have hl := hh.degree i
  have he : base (Fintype.card I) 4 = d := by
    have := h.size
    unfold base
    rw [Nat.ceilDiv_eq_add_pred_div]
    omega
  rw [slack,he,Nat.sub_eq_zero_of_le h.bound,add_zero] at hu
  rw [he] at hl
  exact le_antisymm hu hl

theorem Tight.forced (h : Tight V d) (hx : i ≠ x) (hy : i ≠ y) (hd : x ≠ y)
    (hl : 2 ≤ joint V i x) (hr : 2 ≤ joint V i y) :
    ∀ j, i ≠ j → joint V i j = multiplicity j x y := by
  let e (j : I) := if j = x ∨ j = y then 1 else 0
  have he : ((univ.erase i).filter fun j => j = x ∨ j = y) = {x,y} := by
    ext j
    simp only [mem_filter,mem_erase,mem_univ,and_true,mem_insert,mem_singleton]
    exact ⟨And.right,fun hh => ⟨hh.elim (fun h => h ▸ hx.symm) (fun h => h ▸ hy.symm),hh⟩⟩
  have hes : ∑ j ∈ univ.erase i, e j = 2 := by
    unfold e
    rw [← sum_filter,he,sum_const,card_pair hd]
    decide
  have hb (j) (hj : j ∈ univ.erase i) : e j ≤ (contact V i j).card - 1 := by
    rw [contact_joint _ (mem_erase.mp hj).1.symm]
    unfold e
    split
    · rename_i hxy
      rcases hxy with rfl|rfl <;> omega
    omega
  have hu := repeated h.cover (fun T ht => (h.rows T ht).le) i
  rw [defect,h.degree] at hu
  have hn := h.size
  have ht := (sum_eq_sum_iff_of_le hb).mp (le_antisymm (sum_le_sum hb) (by omega))
  intro j hj
  have hf := ht j (mem_erase.mpr ⟨hj.symm,mem_univ _⟩)
  have hc := contact_card h.cover hj
  rw [contact_joint _ hj] at hc hf
  unfold e at hf
  unfold multiplicity
  split_ifs at hf ⊢ <;> omega

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
