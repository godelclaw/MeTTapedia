import Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalitionGlue

/-!
# Independent local substitutions at each level of a product construction
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
open Finset
open scoped Classical

noncomputable section

open TwoFamilies
variable {I G : Type} [Fintype I] [Fintype G]


structure Family (I G : Type) [Fintype I] where
  table : Table I
  first : I → I
  second : I → I
  label : I → G
  onto : Function.Surjective label
  weight : ℕ
  tests : (G → Bool) → Finset (Finset I)
  valid : ∀ c, Regular (tests c) weight first second (c ∘ label)

def seed : Family Point Unit where
  table := initial
  first i := i+1
  second i := i+ -1
  label _ := ()
  onto := fun _ => ⟨0,rfl⟩
  weight := 12
  tests c := cyclic (c ())
  valid c := standard (c ())

def Family.four (C : Family I G) : Family (Four × I) (Four × G) where
  table := smallTable.prod C.table
  first := withinGroup C.first
  second := withinGroup C.second
  label p := (p.1, C.label p.2)
  onto := by
    rintro ⟨i,x⟩
    obtain ⟨y,rfl⟩ := C.onto x
    exact ⟨(i,y),rfl⟩
  weight := C.weight + Fintype.card I
  tests c := assemble C.table fun i => C.tests fun u => c (i,u)
  valid c := glue C.table fun i => C.valid fun u => c (i,u)

theorem Family.expand (C : Family I G) (r : ℕ) :
    ∃ (J H : Type) (_ : Fintype J) (_ : Fintype H),
      Fintype.card J = 4^r*Fintype.card I ∧ Fintype.card H = 4^r*Fintype.card G ∧
        Nonempty (Family J H) := by
  induction r with
  | zero => exact ⟨I,G,inferInstance,inferInstance,by simp,by simp,⟨C⟩⟩
  | succ r ih =>
    obtain ⟨J,H,_,_,hj,hh,⟨A⟩⟩ := ih
    refine ⟨Four × J,Four × H,inferInstance,inferInstance,?_,?_,⟨A.four⟩⟩
    · rw [Fintype.card_prod,Fintype.card_fin,hj,pow_succ',mul_assoc]
    rw [Fintype.card_prod,Fintype.card_fin,hh,pow_succ',mul_assoc]

theorem many (r : ℕ) : ∃ (J H : Type) (_ : Fintype J) (_ : Fintype H),
    Fintype.card J = 4^r*35 ∧ Fintype.card H = 4^r ∧ Nonempty (Family J H) := by
  simpa using seed.expand r

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
