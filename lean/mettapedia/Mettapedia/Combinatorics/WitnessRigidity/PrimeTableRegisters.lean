import Mettapedia.Combinatorics.WitnessRigidity.AddressMixReread
import Mettapedia.Combinatorics.WitnessRigidity.PrimeTableRead

/-!
# Computing both residues of only the selected address
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrimeTable
open Finset CrossRead AddressMix
open scoped Classical

noncomputable section

variable {I X : Type} [AddCommGroup X] [Fintype I] {C : Code I X} {P : Finset I}
variable {p : ℕ} {x y : Bits I}

variable {Y : Type} [Fintype Y] {U : Finset Y} {a b : Bits Y}
variable {u : Y → Table p X} {ι : X ↪ ZMod p}

abbrev Reg (p : ℕ) (X : Type) := X × Addr p

def store (s : X) (t : Table p X) : Reg p X := (s,lookup t s)

def accumulate (w : I → X) (u : Y → Table p X) (r : Reg p X) (j : I ⊕ Y) (bit : Bool) : Reg p X :=
  if bit then
    match j with
    | .inl i => (r.1 + w i,r.2)
    | .inr y => (r.1,r.2 + lookup (u y) r.1)
  else r

def atBit (w : I → X) (u : Y → Table p X) (z : Bits (I ⊕ Y)) (r : Reg p X) (j : I ⊕ Y) :=
  accumulate w u r j (z j)

omit [Fintype Y] in
theorem data_pass (w : I → X) (u : Y → Table p X) (z : Bits (I ⊕ Y)) :
    ((univ : Finset I).toList.map Sum.inl).foldl (atBit w u z) 0 =
      (sumBits w univ (z ∘ Sum.inl),0) := by
  apply all_sites Sum.inl (atBit w u z) (fun p => (p,0)) w (z ∘ Sum.inl)
  intro i p
  cases h : z (.inl i) <;> simp [atBit,accumulate,h]

omit [Fintype I] in
theorem address_pass (w : I → X) (u : Y → Table p X) (z : Bits (I ⊕ Y)) (key : X) :
    ((univ : Finset Y).toList.map Sum.inr).foldl (atBit w u z) (key,0) =
      store key (sumBits u univ (z ∘ Sum.inr)) := by
  have he : store key (0 : Table p X) = (key,0) := by simp [store,lookup]
  rw [← he]
  apply all_sites
  intro i t
  cases h : z (.inr i) <;>
    simp [store,atBit,accumulate,h,add]

theorem register (w : I → X) (u : Y → Table p X) (z : Bits (I ⊕ Y)) :
    (order I Y).foldl (atBit w u z) 0 =
      store (sumBits w univ (z ∘ Sum.inl))
        (sumBits u univ (z ∘ Sum.inr)) := by
  rw [order,List.foldl_append,data_pass,address_pass]

end

end Mettapedia.Combinatorics.WitnessRigidity.PrimeTable
