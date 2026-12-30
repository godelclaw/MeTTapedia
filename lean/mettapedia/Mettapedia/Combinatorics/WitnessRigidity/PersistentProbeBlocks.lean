import Mettapedia.Combinatorics.WitnessRigidity.PersistentProbeOne

/-!
# Finite sets attaining the increase from r hits to r plus one
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PersistentProbe
open Finset
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {H G W : Finset (Finset I)} {C : Finset I → Finset I} {D N : ℕ}

variable {l : ℕ}

abbrev Site (a k l : ℕ) := Fin a ⊕ (Fin k ⊕ Fin k × Fin l)

def extra (a k l : ℕ) : Finset (Site a k l) := univ.image Sum.inl

def center (i : Fin k) : Site a k l := Sum.inr (Sum.inl i)

def leaf (i : Fin k) (j : Fin l) : Site a k l := Sum.inr (Sum.inr (i,j))

def block (i : Fin k) : Finset (Site a k l) :=
  extra a k l ∪ (univ.erase i).image center ∪ (univ : Finset (Fin l)).image (leaf i)

def blocks (a k l : ℕ) : Finset (Finset (Site a k l)) := univ.image block

theorem extra_card (a k l : ℕ) : (extra a k l).card = a := by
  rw [extra,card_image_of_injective _ Sum.inl_injective]
  simp

theorem extra_subset (i : Fin k) : extra a k l ⊆ block i :=
  subset_union_left.trans subset_union_left

theorem block_center (i j : Fin k) :
    (center i : Site a k l) ∈ block j ↔ i ≠ j := by
  simp [center,block,extra,leaf]

theorem block_leaf (i e : Fin k) (j : Fin l) :
    (leaf i j : Site a k l) ∈ block e ↔ i = e := by
  simp [center,block,extra,leaf,eq_comm]

theorem block_size (i : Fin k) : (block i : Finset (Site a k l)).card ≤ a+(k-1)+l := by
  have hc : ((univ.erase i).image (center (a := a) (l := l))).card ≤ k-1 :=
    card_image_le.trans (by simp)
  have hl : ((univ : Finset (Fin l)).image (leaf (a := a) i)).card ≤ l :=
    card_image_le.trans (by simp)
  refine (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans ?_) hl)
  exact Nat.add_le_add (extra_card _ _ _).le hc

theorem blocks_common (hk : 2 ≤ k) :
    common univ (blocks a k l) = extra a k l := by
  apply Subset.antisymm
  · intro x hx
    have hh (i : Fin k) : x ∈ block i :=
      (mem_common.mp hx).2 _ (mem_image_of_mem block (mem_univ i))
    rcases x with x|i|⟨i,j⟩
    · simp [extra]
    · exact (block_center i i |>.mp (hh i) rfl).elim
    let _ : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr hk
    obtain ⟨e,he⟩ := exists_ne i
    exact (he (block_leaf i e j |>.mp (hh e)).symm).elim
  intro x hx
  refine mem_common.mpr ⟨mem_univ _,?_⟩
  intro Z hz
  obtain ⟨i,_,rfl⟩ := mem_image.mp hz
  exact extra_subset _ hx

end

end Mettapedia.Combinatorics.WitnessRigidity.PersistentProbe
