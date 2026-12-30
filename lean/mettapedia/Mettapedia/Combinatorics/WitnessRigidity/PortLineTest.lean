import Mettapedia.Combinatorics.WitnessRigidity.PortLineDecode
import Mettapedia.Combinatorics.WitnessRigidity.PortLineListing

/-!
# Local changes checked by the parity of the neighbors
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PortLine
open Finset CrossRead SkipLaw SkipTrace SkipEdge SkipLoad RereadGap TripleCNF
open scoped Classical

noncomputable section

open scoped BigOperators

variable {I A : Type*} {G : I → I → Prop} {m : ℕ} {s : Slots I I m}
variable {i j : I} {x : Bits I} {d y : I → Bits A} {a : A}

def Checked (s : Slots I I m) (d y : I → Bits A) :=
  ∀ i a, y i a ≠ d i a → scan s y i a ≠ scan s d i a

def feasible (s : Slots I I m) (d : I → Bits A) (x : Bits I) (y : I → Bits A) :=
  Locked d x y ∧ Checked s d y

theorem marked_of_change (h : Locked d x y) (hi : y i a ≠ d i a) :
    x i = true := by
  cases he : x i
  · exact (hi (congrFun (h i he) a)).elim
  rfl

theorem Listing.locality (hs : Listing s G) :
    Local G (feasible s (A := A)) := by
  refine ⟨fun _ _ => ⟨fun _ _ => rfl,fun _ _ h => (h rfl).elim⟩,?_,?_⟩
  · intro d x y hx h
    funext i a
    by_contra hn
    obtain ⟨j,hg,hj⟩ := hs.another (h.2 i a hn)
    exact hx hg (marked_of_change h.1 hn) (marked_of_change h.1 hj)
  · exact fun _ _ _ hl hu => ⟨hl,fun i a hi => hs.single (hu i a hi)⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.PortLine
