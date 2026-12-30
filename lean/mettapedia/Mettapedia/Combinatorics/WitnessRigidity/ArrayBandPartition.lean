import Mettapedia.Combinatorics.WitnessRigidity.ArrayBandSize

/-!
# Partitioning any narrow range of weights into small independent groups
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayBand
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}

variable {G H : Finset I} {Z : I → Finset J} {X Y : Finset J}


variable [Fintype J]

theorem partition (hw : ∀ x, degree G Z x ≤ u)
    (hu : 0 < u) (hb : 0 < b) (hg : 0 < g) (hs : G.card ≤ b*u)
    (hh : ∀ i ∈ G, 4*((g*b)^2)^2 ≤ (Z i).card) :
    ∃ H ⊆ G, g*(G \ H).card ≤ 2*G.card ∧ ∃ f, Clusters H Z u b f := by
  let w := g*b
  let l := w^2
  have hp : 0 < w := by unfold w; positivity
  have hl : 0 < l := pow_pos hp _
  let F := fun i X => 2*u < hits G Z i l w X
  have he (i) (_ : i ∈ G) : g*(univ.filter (F i)).card ≤
      (univ : Finset (Finset J)).card :=
    overloaded Z i hu hl hs (by unfold l w; rw [sq])
  obtain ⟨X,_,hx⟩ := low_count G univ univ_nonempty F he
  obtain ⟨a,ha⟩ := boundary G (fun i => count X (Z i)) hp (show g*b ≤ w from le_rfl)
  let A := G.filter fun i => F i X
  let B := G.filter fun i => (count X (Z i)+a)%w < b
  let H := G \ (A ∪ B)
  have ht : H ⊆ G := sdiff_subset
  refine ⟨H,ht,?_,_,classes hw hl ht (fun i hi => hh i (ht hi)) (X := X) (a := a) ?_ hp ?_⟩
  · have hd : G \ H ⊆ A ∪ B := by
      intro i hi
      obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
      exact of_not_not fun h => hn (mem_sdiff.mpr ⟨hi,h⟩)
    apply (Nat.mul_le_mul_left g ((card_le_card hd).trans (card_union_le ..))).trans
    rw [mul_add,two_mul]
    exact Nat.add_le_add hx ha
  · intro i hi
    exact le_of_not_gt fun h => (mem_sdiff.mp hi).2
      (mem_union_left _ (mem_filter.mpr ⟨ht hi,h⟩))
  intro i hi
  exact le_of_not_gt fun h => (mem_sdiff.mp hi).2
    (mem_union_right _ (mem_filter.mpr ⟨ht hi,h⟩))

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayBand
