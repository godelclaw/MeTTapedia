import Mettapedia.Combinatorics.WitnessRigidity.ClauseGraphConverse

/-!
# Local observation survives shared and complemented variables
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ClauseGraph
open Mettapedia.Combinatorics.WitnessRigidity.ChainGraph
open Mettapedia.Combinatorics.WitnessRigidity.RepeatChain
open Mettapedia.Combinatorics.WitnessRigidity.Comparison
open Mettapedia.Combinatorics.WitnessRigidity.ProofPullback
open scoped Classical

variable {V X Y : Type*} {m n : ℕ}

noncomputable section

def split (Z : X → Y → Input V) (o : V → Bool) :=
  ∀ i, localTo (o i) (fun x y => Z x y i)

variable {Z : X → Y → Input V} {o : V → Bool} {H : Formula V m}

theorem split.literal_bit (g : split Z o) (l : V × Bool) :
    localTo (o l.1) (fun x y => truth (Z x y) l) := by
  have t := g l.1
  cases e : o l.1 <;> rw [e] at t
  · intro y x w
    have r : Z x y l.1 = Z w y l.1 := t y x w
    simp [truth,r]
  intro x y w
  have r : Z x y l.1 = Z x w l.1 := t x y w
  simp [truth,r]

theorem split.input (o : V → Bool) : split (combine o) o := by
  intro i
  cases e : o i
  · exact fun y x z => (right_read x y i e).trans (right_read z y i e).symm
  exact fun x y w => (left_read x y i e).trans (left_read x w i e).symm

theorem split.clause (g : split Z o) (H : Formula V m) (i : Fin m) :
    split (fun x y => values H (Z x y) i) (owners H o i) :=
  fun j => g.literal_bit (H.atom i j)

theorem split.observers (g : split Z o) {C : Tables H} (c : localTables H o C) :
    byVertex (fun x y => colour H C (Z x y)) := by
  rintro (a|l|⟨i,t,r⟩)
  · exact ProofPullback.fixed _
  · have h : oneParty (fun x y => truth (Z x y) l) := ⟨_,g.literal_bit l⟩
    exact h.map paint
  exact substitute (Z := fun x y => values H (Z x y) i)
    (o := owners H o i) (f := C i (.inner t r)) (g.clause H i) ((c i).1.owner _)

theorem split.initial [Fintype X] (g : split Z o) (H : Formula V m) (i : Fin m) :
    single (localSource H Z i) :=
  single_any (z := fun x y => values H (Z x y) i) (fun j => ⟨_,g.clause H i j⟩)

end

end Mettapedia.Combinatorics.WitnessRigidity.ClauseGraph
