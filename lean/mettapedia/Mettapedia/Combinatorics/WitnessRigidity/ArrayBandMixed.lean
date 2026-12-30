import Mettapedia.Combinatorics.WitnessRigidity.ArrayBandDigits

/-!
# Selecting local tests for a prescribed set of single-incidence labels
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayBand
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}

variable {G H : Finset I} {Z : I → Finset J} {X Y : Finset J}

variable {f : I → ℕ} {P : Finset ℕ}

variable {D : Finset (Fin b × Fin b)} {z : I → Fin b × Fin b}


def chosen (G : Finset I) (z : I → Fin b × Fin b) (D : Finset (Fin b × Fin b)) :=
  G.filter fun i => z i ∈ D

def tag (D : Finset (Fin b × Fin b)) (x : Fin b × Fin b) : Option (↥D) :=
  if h : x ∈ D then some ⟨x,h⟩ else none

theorem Proper.restrict (hd : Proper V H z) (hg : G ⊆ H) : Proper V G z :=
  fun i hi j hj => hd i (hg hi) j (hg hj)

theorem Proper.tagged (hd : Proper V G z) :
    Proper V (chosen G z D) (fun i => tag D (z i)) := by
  intro i hi j hj hh he
  obtain ⟨hi,hl⟩ := mem_filter.mp hi
  obtain ⟨hj,hr⟩ := mem_filter.mp hj
  simp only [tag,dite_eq_left hl,dite_eq_left hr,Option.some.injEq,Subtype.mk.injEq] at he
  exact hd i hi j hj hh he

theorem mixed (hd : Proper V G z) (hk : 0 < k)
    (ht : 2*G.card+(D.card+1+2*b)*k ≤ r*k) :
    ∃ F : Fin r → Finset I, Panel G V k F ∧
      (∑ c, (F c).card)+(chosen G z D).card ≤ 2*G.card := by
  let S := chosen G z D
  have hs : S ⊆ G := filter_subset ..
  have he : (G \ S).card+S.card = G.card := card_sdiff_add_card_eq_card hs
  obtain ⟨A,ha,hi,hw,hA⟩ := single _ hk (hd.tagged (D := D))
  obtain ⟨B,hb,hj,hv,hB⟩ := double _ hk (hd.restrict (show G \ S ⊆ G from sdiff_subset))
  rw [Fintype.card_option,Fintype.card_coe] at hA
  have hc : (A ∪ B).card ≤ r := by
    apply le_of_mul_le_mul_right _ hk
    apply (Nat.mul_le_mul_right k (card_union_le ..)).trans
    have hh := Nat.mul_le_mul_left (D.card+1+2*b) (Nat.sub_le k 1)
    change A.card*k ≤ S.card+(D.card+1)*(k-1) at hA
    linarith
  have hu : ∀ T ∈ A ∪ B, T ⊆ G := fun T ht => (mem_union.mp ht).elim
    (fun h => (hi _ h).trans hs) (fun h => (hj _ h).trans sdiff_subset)
  obtain ⟨F,hF,hm⟩ := pad (ha.join hb) hu hc
  refine ⟨F,hF,?_⟩
  rw [hm]
  change work (A ∪ B) + S.card ≤ _
  change work A ≤ S.card at hw
  linarith [work_union A B]

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayBand
