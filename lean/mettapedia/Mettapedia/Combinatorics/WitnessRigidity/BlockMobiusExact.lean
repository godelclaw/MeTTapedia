import Mettapedia.Combinatorics.WitnessRigidity.BlockMobiusFormula

/-!
# Full covers and signed cancellation over whole atoms
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BlockMobius
open Finset
open scoped Classical

variable {I J R : Type*} [DecidableEq I] [DecidableEq J] [CommRing R]

noncomputable section

open OrderedBlocks

variable {s : Finset J} {A : Finset I → Prop} {E : Finset J → Finset I}
  {a : Finset J → R} {w : Finset I → R}

def exactCost (A : Finset I → Prop) (b : Finset I) (w : Finset I → R) :=
  evaluate A b w (fun x => if x = ∅ then 1 else 0)

theorem exactCover (h : Realizes s A E) (m : Multiplicative s a)
    (p : ∀ t ⊆ s, t.Nonempty → w (E t) = -a t) :
    exactCost A (E s) w = (-1 : R)^s.card * a s := by
  rw [exactCost,transform h m p,sum_eq_single ∅]
  · simp [h.empty]
  · intro t ht ne
    have d : E t ≠ ∅ :=
      fun g => ne (h.inj _ (mem_powerset.mp ht) _ (empty_subset _) (g.trans h.empty.symm))
    simp [d]
  simp

def signBlock (R : Type*) [CommRing R] (b : Finset I) := (-1 : R)^(b.card+1)

theorem signed (R : Type*) [CommRing R] (h : Realizes s A E) (mono : Monotone E) :
    exactCost A (E s) (signBlock R) = (-1:R)^((E s).card+s.card) := by
  let a (t) := (-1:R)^(E t).card
  have m : Multiplicative s a := by
    refine ⟨by simp [a,h.empty],?_⟩
    intro u hu v hv
    unfold a
    rw [← pow_add,h.sub _ hu _ hv,card_sdiff_of_subset (mono hv),
      Nat.sub_add_cancel (card_le_card (mono hv))]
  rw [pow_add,mul_comm]
  apply exactCover h m
  intro t _ _
  simp [a,signBlock,pow_succ]

end

end Mettapedia.Combinatorics.WitnessRigidity.BlockMobius
