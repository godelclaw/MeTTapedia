import Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesNeighbors

/-!
# Exact upper bound for the extra width of a merged term
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
open Finset Module
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}
variable {F : I → ℝ} {w : Fin (b+1) → J → ℝ} {f g : J → ℝ}

open PairGround PersistentProbe

variable {c q l v : ℕ}

def newSites (C : Finset I → Finset I) (A : Finset I) (y x : I) :=
  C (replace A x y) \ (C A ∪ insert y A)

def merge (C : Finset I → Finset I) (A : Finset I) (y : I) :=
  (C A).erase y ∪ A.biUnion (newSites C A y)

theorem Fan.extra (f : Fan G C A y) (h : Rows G C b (b+a)) (hx : x ∈ A) :
    (newSites C A y x).card ≤ (a-(C A).card) + (holes G C A x).card := by
  let T := C (replace A x y)
  let U := C A ∪ insert y A
  have ht : x ∈ T ∩ U := mem_inter.mpr
    ⟨f.back h hx,mem_union_right _ (mem_insert_of_mem hx)⟩
  have hs : C A ⊆ (T ∩ U).erase x ∪ insert y (holes G C A x) := by
    intro z hz
    by_cases hn : z ∈ insert y (holes G C A x)
    · exact mem_union_right _ hn
    have hu := f.shared h hx hz (fun h => hn (mem_insert.mpr (.inl h)))
      (fun h => hn (mem_insert_of_mem h))
    have he : z ≠ x := fun he => disjoint_right.mp (h.disj _ f.center) hz (he.symm ▸ hx)
    exact mem_union_left _ (mem_erase.mpr ⟨he,mem_inter.mpr ⟨hu,mem_union_left _ hz⟩⟩)
  have hc := (card_le_card hs).trans (card_union_le ..)
  rw [card_erase_of_mem ht] at hc
  have hp := card_pos.mpr (show (T ∩ U).Nonempty from ⟨_,ht⟩)
  have hi := card_insert_le y (holes G C A x)
  have hw : b + T.card ≤ b+a := h.budget _ (f.all x hx)
  change (T \ U).card ≤ _
  rw [card_sdiff,inter_comm U T]
  omega

theorem Fan.width (f : Fan G C A y) (h : Rows G C b (b+a)) :
    (merge C A y).card ≤ (C A).card-1 + b*(a-(C A).card) + defect G C A := by
  have hu := (card_biUnion_le (s := A) (t := newSites C A y)).trans
    (sum_le_sum (fun _ hx => f.extra h hx))
  rw [sum_add_distrib,sum_const,smul_eq_mul,h.size _ f.center] at hu
  rw [merge,add_assoc]
  apply (card_union_le ..).trans
  rw [card_erase_of_mem f.outer]
  exact Nat.add_le_add_left hu _

theorem Fan.budget (f : Fan G C A y) (h : Rows G C b (b+a)) (hb : 1 ≤ b) :
    (merge C A y).card + 1 ≤ a + b*faults G C a A := by
  have he := h.budget _ f.center
  have hp := card_pos.mpr (show (C A).Nonempty from ⟨_,f.outer⟩)
  have hh := Nat.le_mul_of_pos_left (defect G C A) hb
  have := f.width h
  rw [faults,mul_add]
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
