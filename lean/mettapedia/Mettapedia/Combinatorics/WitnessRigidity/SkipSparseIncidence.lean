import Mettapedia.Combinatorics.WitnessRigidity.SkipMaskReport

/-!
# Finite incidence counts with both orientations
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SkipSparse
open Finset CrossMass CrossRead SkipLaw SkipTrace SkipEdge SkipMask
open scoped Classical

variable {I B : Type*}

noncomputable section

variable {G : I → I → Prop} {A K T V W : Finset I} {p : I × I} {i j : I} {k : ℕ}
variable [Fintype I]

def between (G : I → I → Prop) (A T : Finset I) :=
  (arcs G).filter fun p => p.1 ∈ A ∧ p.2 ∈ T

def countTo (G : I → I → Prop) (A T : Finset I) := (between G A T).card

@[simp] theorem mem_between : p ∈ between G A T ↔ G p.1 p.2 ∧ p.1 ∈ A ∧ p.2 ∈ T := by
  simp [between]

theorem more (G : I → I → Prop) (ha : A ⊆ V) (ht : T ⊆ W) :
    countTo G A T ≤ countTo G V W :=
  card_le_card fun _ h => by
    obtain ⟨hg,hi,hj⟩ := mem_between.mp h
    exact mem_between.mpr ⟨hg,ha hi,ht hj⟩

theorem reverse (hs : ∀ i j, G i j → G j i) (A T : Finset I) :
    countTo G A T = countTo G T A := by
  have hh (A T : Finset I) : countTo G A T ≤ countTo G T A := by
    apply card_le_card_of_injOn Prod.swap _ Prod.swap_injective.injOn
    intro p hp
    obtain ⟨hg,hi,hj⟩ := mem_between.mp hp
    exact mem_between.mpr ⟨hs _ _ hg,hj,hi⟩
  exact le_antisymm (hh _ _) (hh _ _)

theorem left_add (G : I → I → Prop) (h : Disjoint A K) (T : Finset I) :
    countTo G (A ∪ K) T = countTo G A T + countTo G K T := by
  have he : between G (A ∪ K) T = between G A T ∪ between G K T := by
    ext; simp; tauto
  have hd : Disjoint (between G A T) (between G K T) :=
    disjoint_left.mpr fun _ hp hq => disjoint_left.mp h
      (mem_between.mp hp).2.1 (mem_between.mp hq).2.1
  rw [countTo,he,card_union_of_disjoint hd]
  rfl

theorem right_add (hs : ∀ i j, G i j → G j i) (h : Disjoint A K) (T : Finset I) :
    countTo G T (A ∪ K) = countTo G T A + countTo G T K := by
  rw [reverse hs,left_add _ h,reverse hs A,reverse hs K]

theorem inside (hs : ∀ i j, G i j → G j i) (h : Disjoint A T) :
    countTo G A A + 2 * countTo G A T ≤ countTo G (A ∪ T) (A ∪ T) := by
  rw [left_add _ h,right_add hs h,right_add hs h,reverse hs T A]
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.SkipSparse
