import Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchorAllowed

/-!
# A digit distinguishes any two nested active sets in rank order
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchor
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade ArrayBand

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}

variable {h e v : ℕ}

variable {D E : Finset (Fin r)} {x y : Mask r l}

variable {f : ℕ}


theorem allowed_cases (hx : x ∈ allowed D b l e) :
    (D.card = 1 ∧ x ∈ box D l ((e+1)^2) ∧ x ∉ box D l (e^2)) ∨
    (D.card = 2 ∧ x ∈ box D l (e^2) ∧ x ∉ box D l (marks b e)) ∨
    (D.card = 3 ∧ x ∈ box D l (marks b e)) := by
  unfold allowed at hx
  split_ifs at hx with h₁ h₂ h₃
  · exact .inl ⟨h₁,mem_sdiff.mp hx⟩
  · exact .inr (.inl ⟨h₂,mem_sdiff.mp hx⟩)
  · exact .inr (.inr ⟨h₃,hx⟩)
  exact (notMem_empty _ hx).elim

theorem allowed_small (hx : x ∈ allowed D b l e) (he : e < b) :
    x ∈ box D l (b^2) := by
  rcases allowed_cases hx with ⟨_,h,_⟩|⟨_,h,_⟩|⟨_,h⟩
  · exact smaller _ _ (Nat.pow_le_pow_left he 2) h
  · exact smaller _ _ (Nat.pow_le_pow_left he.le 2) h
  exact smaller _ _ ((marks_le b e).trans (Nat.pow_le_pow_left he.le 2)) h

theorem restrict_box (hy : y ∈ box E l s) (h : D ⊆ E)
    (ht : s ≤ t) (ha : ∀ j ∈ D, x j = y j) : x ∈ box D l t := by
  apply mem_box.mpr
  intro j hj
  rw [ha j hj]
  exact (mem_box.mp hy j (h hj)).trans_le ht

theorem apart (hx : x ∈ allowed D b l e) (hy : y ∈ allowed E b l f)
    (h : D ⊆ E) (hd : D.card < E.card) (he : f ≤ e) :
    ∃ j ∈ D, x j ≠ y j := by
  by_contra! ha
  have hm : marks b f ≤ marks b e :=
    Nat.mul_le_mul_left b (Nat.sub_le_sub_right he _)
  have ht := Nat.pow_le_pow_left he 2
  rcases allowed_cases hx with ⟨h₁,_,hn⟩|⟨h₂,_,hn⟩|⟨h₃,_⟩ <;>
    rcases allowed_cases hy with ⟨h₄,hy,_⟩|⟨h₅,hy,_⟩|⟨h₆,hy⟩ <;> try omega
  · exact hn (restrict_box hy h ht ha)
  · exact hn (restrict_box hy h ((marks_le b f).trans ht) ha)
  exact hn (restrict_box hy h hm ha)

theorem one_disjoint (hd : D.card = 1) (he : f < e) :
    Disjoint (allowed D b l f) (allowed D b l e) := by
  apply disjoint_left.mpr
  intro x hx hy
  simp only [allowed,ite_eq_left hd,mem_sdiff] at hx hy
  exact hy.2 (smaller _ _ (Nat.pow_le_pow_left he 2) hx.1)

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchor
