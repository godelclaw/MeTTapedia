import Mettapedia.Combinatorics.WitnessRigidity.ClauseLiftExact
import Mettapedia.Combinatorics.WitnessRigidity.SignedSearchSeparation

/-!
# The 128 monotone witness coordinates

An index carries three selector bits and the two high value bits.
The missing bit is supplied by the requirement to violate the vertex.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ClauseLift
open Finset SignedSearch
open scoped Classical

noncomputable section

abbrev Index := V × U × Pair

theorem dimension : Fintype.card Index = 128 := by simp [Index,U,V,Pair]

def encode (l : Label) : Index := (l.1,l.2.1,high l.2.2)
def decode (h : U) (i : Index) : Label := (i.1,i.2.1,complete (move i.1 h) i.2.2)
def pos (x : E) (i : Index) : Prop := (view i.1 x).1 = i.2.1
def neg (h : U) (y : Column) (i : Index) : Prop :=
  (view i.1 y.2).1 ^^^ (i.2.1 &&& (view i.1 y.1).1) ≠ complete (move i.1 h) i.2.2

theorem emits (h : U) (x : E) (y : Column) (l : Label) (ok : Legal h l x y) :
    pos x (encode l) ∧ ¬neg h y (encode l) := by
  refine ⟨ok.1,?_⟩
  simp only [neg,encode,not_not,restore ok,cancel,recover _ _ ok.2.2]

theorem accepts (h : U) (i : Index) (x : E) (y : Column)
    (hx : pos x i) (hy : ¬neg h y i) : Legal h (decode h i) x y := by
  have wrong : ∀ a : U, ∀ b : Pair, even (a ^^^ complete a b) = true := by decide +kernel
  refine ⟨hx,?_,wrong _ _⟩
  change (view i.1 (read x y)).1 = complete (move i.1 h) i.2.2
  rw [reading]
  unfold pos at hx
  simp only [read,plus,times,hx]
  exact not_not.mp hy

def Separates (h : U) (a : Formula Index) : Prop :=
  (∀ x, a.val (pos x)) ∧ (∀ y, ¬a.val (neg h y))

end

end Mettapedia.Combinatorics.WitnessRigidity.ClauseLift
