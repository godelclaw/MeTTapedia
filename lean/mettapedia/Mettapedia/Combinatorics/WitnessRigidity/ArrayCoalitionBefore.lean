import Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalitionTail

/-!
# Labelled pair observations supply exactly the missing small budgets
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
open Finset
open scoped Classical

noncomputable section

open TwoFamilies
variable {I : Type} [Fintype I] {V A B : Finset (Finset I)}
variable {i x y : I} {d : ℕ} {u : Bool}
variable {C : Family I I} {t : ℕ}


def peak (p : I → I → ℕ) (i : I) := (univ.erase i).sup (p i)

theorem one_budget (V : Finset (Finset I)) (i : I) :
    visible V i 1 = joint V i i - peak (joint V) i := by
  rw [← weight_joint]
  have hb (j) : (contact V i j).card +
      (exposed (column V i) (rivals V i) {j}).card = (column V i).card :=
    one_label _ _ _
  have hn := remaining_le (column V i) (rivals V i) (F := ∅) (by simp : (∅ : Finset I).card ≤ 1)
  simp only [exposed,notMem_empty,false_implies,implies_true,filter_true] at hn
  unfold visible
  apply le_antisymm
  · have he : peak (joint V) i ≤ (column V i).card-remaining (column V i) (rivals V i) 1 := by
      apply Finset.sup_le
      intro j hj
      rw [← contact_joint _ (mem_erase.mp hj).1.symm]
      have ht := remaining_le (column V i) (rivals V i) (F := {j}) (by simp : ({j} : Finset I).card ≤ 1)
      have := hb j
      omega
    omega
  obtain ⟨F,hF,he⟩ := minimizer (column V i) (rivals V i) 1
  rcases Nat.eq_zero_or_pos F.card with h0|hp
  · rw [card_eq_zero.mp h0] at he
    simp [exposed] at he
    omega
  obtain ⟨j,rfl⟩ := card_eq_one.mp (by omega : F.card = 1)
  have hc : (contact V i j).card ≤ peak (joint V) i := by
    by_cases hj : i = j
    · subst j
      simp [contact,affected,rivals]
    rw [contact_joint _ hj]
    exact Finset.le_sup (f := joint V i) (mem_erase.mpr ⟨Ne.symm hj,mem_univ _⟩)
  have := hb j
  omega

def recover (d : ℕ) (p : I → I → ℕ) (a : I → Bool) (i : I) (t : ℕ) : ℕ :=
  if t = 0 then d else if t = 1 then d - peak p i else tailValue d t (a i)

theorem Tight.recover_all (h : Tight V d) (i : I) (t : ℕ) :
    recover d (joint V) (bit d V) i t = visible V i t := by
  unfold recover
  split_ifs with h0 h1
  · rw [h0,no_budget,h.degree]
  · rw [h1,one_budget,← weight_joint,h.degree]
  exact (h.tail i (by omega)).symm

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
