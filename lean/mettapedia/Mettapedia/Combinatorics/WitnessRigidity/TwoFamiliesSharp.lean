import Mettapedia.Combinatorics.WitnessRigidity.PersistentProbePairs
import Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesDeletion

/-!
# Sharpness for fixed sizes, and the stronger inequality for variable sizes
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
open Finset Module
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}
variable {F : I → ℝ} {w : Fin (b+1) → J → ℝ} {f g : J → ℝ}

open PersistentProbe

theorem symmetric (h : Pairs L P Q) (ha : ∀ i ∈ L, (P i).card ≤ a)
    (hb : ∀ i ∈ L, (Q i).card ≤ b) :
    (∑ i ∈ L, PersistentProbe.weight (P i).card (Q i).card) ≤ 1 ∧ L.card ≤ (a+b).choose a := by
  refine ⟨h.bollobas,?_⟩
  have hh := h.capacity (fun _ => 1) (N := (a+b).choose a)
  simpa using hh fun i hi => by
    rw [mul_one]
    apply (Nat.choose_le_choose _ (Nat.add_le_add_left (hb i hi) (P i).card)).trans
    rw [Nat.choose_symm_add,Nat.choose_symm_add (a := a)]
    exact Nat.choose_le_choose _ (Nat.add_le_add_right (ha _ hi) _)

theorem extremal (a b : ℕ) :
    ∃ (I : Type) (P Q : Fin ((a+b).choose a) → Finset I),
      Pairs univ P Q ∧ (∀ i, (P i).card = a) ∧ (∀ i, (Q i).card = b) := by
  let I := Fin (a+b)
  let U : Finset I := univ
  have hu : U.card = a+b := by simp [U,I]
  have hc : Fintype.card (↥(U.powersetCard a)) = (a+b).choose a := by
    rw [Fintype.card_coe,card_powersetCard,hu]
  let e := (Fintype.equivFinOfCardEq hc).symm
  let P := fun i => (e i).val
  have hp (i) : P i ∈ U.powersetCard a := (e i).property
  refine ⟨I,P,fun i => U \ P i,⟨?_,?_⟩,fun i => (mem_powersetCard.mp (hp i)).2,?_⟩
  · exact fun _ _ => disjoint_left.mpr fun _ hi hx => (mem_sdiff.mp hx).2 hi
  · intro i _ j _ hn
    by_contra he
    have hd : Disjoint (P i) (U \ P j) :=
      disjoint_left.mpr fun k hi hx => he ⟨k,hi,hx⟩
    have hs : P i ⊆ P j := fun y hy => by
      by_contra ht
      exact disjoint_left.mp hd hy (mem_sdiff.mpr ⟨mem_univ _,ht⟩)
    exact hn (e.injective (Subtype.ext (eq_of_subset_of_card_le hs
      ((mem_powersetCard.mp (hp j)).2.trans (mem_powersetCard.mp (hp i)).2.symm).le)))
  intro i
  obtain ⟨hs,he⟩ := mem_powersetCard.mp (hp i)
  rw [card_sdiff_of_subset hs]
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
