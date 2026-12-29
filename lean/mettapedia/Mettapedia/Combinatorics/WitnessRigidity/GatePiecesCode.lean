import Mettapedia.Combinatorics.WitnessRigidity.GatePiecesOwner

/-!
# Count short records independently of the size of an accepting trace
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.GatePieces
open Finset DynamicCover
open scoped Classical

noncomputable section

variable {I H : Type*} {k s b : ℕ} {D : DAG I H k} {x : I → Bool}
variable {g h t : H} {L R : List (H × H)} {i : I}

structure Code (H : Type*) (b : ℕ) where
  steps : List (H × H)
  bounded : steps.length ≤ b

def Code.word (c : Code H b) (i : Fin b) := c.steps[i.val]?

theorem Code.injective : Function.Injective (Code.word (H := H) (b := b)) := by
  rintro ⟨A,ha⟩ ⟨B,hb⟩ he
  have hh : A = B := by
    refine List.ext_getElem?' fun i hi => ?_
    exact congrFun he ⟨i,lt_of_lt_of_le hi (max_le ha hb)⟩
  subst B
  rfl

instance [Fintype H] : Fintype (Code H b) := Fintype.ofInjective Code.word Code.injective

theorem Code.count [Fintype H] :
    Fintype.card (Code H b) ≤ (Fintype.card H ^ 2 + 1)^b := by
  simpa [Fintype.card_fun,sq] using
    Fintype.card_le_of_injective (Code.word (H := H) (b := b)) Code.injective

def certify (D : DAG I H k) (s : ℕ) (g : H) (c : Code H b) (x : I → Bool) :=
  Partial D s g x c.steps

theorem exactly (hs : k ≤ 2*s) (hb : (D.scope g).card < (s+1)*(b+1)) :
    D.yes g x ↔ ∃ c : Code H b, certify D s g c x := by
  refine ⟨fun hy => ?_,fun ⟨_,h⟩ => h.accept⟩
  obtain ⟨L,hL⟩ := decompose hs _ hy
  have hl := lt_of_le_of_lt hL.short hb
  have ht : L.length < b+1 := lt_of_mul_lt_mul_left' hl
  exact ⟨⟨L,Nat.lt_succ_iff.mp ht⟩,hL⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.GatePieces
