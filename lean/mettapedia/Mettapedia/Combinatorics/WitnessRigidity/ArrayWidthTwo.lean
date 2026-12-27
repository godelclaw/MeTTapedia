import Mettapedia.Combinatorics.WitnessRigidity.ArrayWidthDistinguish

/-!
# Two observations separate every pair when disagreements are confined to the pair
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayWidth
open Finset Matrix WideMinors GenericCompletion SharpPairs DisjointCosets ReachableRows BooleanEndpoint
open scoped Classical

variable {K J : Type*} {r a n : ℕ}

variable [Field K] {B : Table a J K} {j : Fin (a+1) → J} {x y : J}

def Local (B : Table a J K) (j : Fin (a+1) → J) :=
  ∀ i k l, l ≠ i → l ≠ k → extended B i (j l) = extended B k (j l)

theorem injective (span : Spans B (a+1)) (loc : Local B j) (inj : Function.Injective j)
    (hx : x ∉ Set.range j) (hy : y ∉ Set.range j) (ne : x ≠ y) :
    Function.Injective (fun i => (extended B i x,extended B i y)) := by
  classical
  intro i k eq
  by_contra diff
  let t := (univ.erase i).erase k
  let s := t.image j
  have out (z) (hz : z ∉ Set.range j) : z ∉ s := by
    rintro h
    obtain ⟨l,_,hl⟩ := mem_image.mp h
    exact hz ⟨l,hl⟩
  have card : a+1 ≤ (insert x (insert y s)).card := by
    rw [card_insert_of_notMem (by simp [ne,out x hx]),card_insert_of_notMem (out y hy)]
    unfold s t
    rw [card_image_of_injective _ inj,card_erase_of_mem (by simp [Ne.symm diff]),
      card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
    have pos : 0 < a := by
      by_contra! h
      obtain rfl := Nat.eq_zero_of_le_zero h
      exact diff (Fin.ext (by omega))
    omega
  apply diff
  refine span.separates card ?_
  intro z hz
  rcases mem_insert.mp hz with rfl | hz
  · exact congrArg Prod.fst eq
  rcases mem_insert.mp hz with rfl | hz
  · exact congrArg Prod.snd eq
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hz
  obtain ⟨lk,li⟩ := mem_erase.mp hl
  exact loc i k l (mem_erase.mp li).1 lk

end Mettapedia.Combinatorics.WitnessRigidity.ArrayWidth
