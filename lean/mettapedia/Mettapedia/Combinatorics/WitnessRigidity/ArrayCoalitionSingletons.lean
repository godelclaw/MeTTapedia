import Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalitionRepeated

/-!
# Singleton supports contribute exactly the unspent budget
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
open Finset
open scoped Classical

noncomputable section

variable {I J K : Type} {S A B : Finset I} {T U F : Finset J} {R : I → J → Prop}
variable {u n m b k d t w p r l s q a g : ℕ}


theorem supplement (h : Hits A R T) (hf : F.card ≤ t) :
    remaining A R t ≤ (exposed A R F).card-(t-F.card) := by
  have he : Hits (exposed A R F) R T := fun i hi => h i (mem_exposed.mp hi).1
  obtain ⟨G,_,hg,hc⟩ := he.trim 0 (t-F.card)
  have hh : (F ∪ G).card ≤ t := (card_union_le ..).trans (by omega)
  have heq : exposed A R (F ∪ G) = exposed (exposed A R F) R G := by
    ext x
    simp only [mem_exposed,mem_union]
    grind
  apply (remaining_le A R hh).trans
  rw [heq]
  simpa using hc

theorem singletons (F U : Finset J)
    (hu : ∀ j ∉ U, (affected A R j).card ≤ 1) :
    (exposed A R (F ∩ U)).card ≤ (exposed A R F).card + (F.card-(F ∩ U).card) := by
  let G := affected A R
  have ht := sum_le_sum (s := F \ U) fun j hj => hu j (mem_sdiff.mp hj).2
  rw [sum_const,smul_eq_mul,mul_one] at ht
  have hh : (F.biUnion G).card ≤ ((F ∩ U).biUnion G).card + (F \ U).card := by
    have hu : (F ∩ U) ∪ (F \ U) = F := by ext; simp; tauto
    have he : F.biUnion G = (F ∩ U).biUnion G ∪ (F \ U).biUnion G := by
      rw [← union_biUnion,hu]
    rw [he]
    exact (card_union_le ..).trans (Nat.add_le_add_left (card_biUnion_le.trans ht) _)
  have := accounting A R F
  have := accounting A R (F ∩ U)
  have := card_sdiff_add_card_inter F U
  unfold G at hh
  omega

theorem reduced (h : Hits A R T) (U : Finset J)
    (hu : ∀ j ∉ U, (affected A R j).card ≤ 1) (t : ℕ) :
    ∃ B ⊆ U, B.card ≤ t ∧
      remaining A R t = A.card-(B.biUnion (affected A R)).card-(t-B.card) := by
  obtain ⟨F,hF,hc⟩ := minimizer A R t
  have hh := (card_le_card (inter_subset_left (s₁ := F) (s₂ := U))).trans hF
  have := singletons F U hu
  have := supplement h hh
  have := accounting A R (F ∩ U)
  refine ⟨_,inter_subset_right,hh,?_⟩
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
