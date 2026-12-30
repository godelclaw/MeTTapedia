import Mettapedia.Combinatorics.WitnessRigidity.AddressMixRead
import Mettapedia.Combinatorics.WitnessRigidity.AddressMixFold

/-!
# Accumulating one selected address without storing the data word
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AddressMix
open Finset CrossRead
open scoped Classical

noncomputable section

variable {I X : Type} [AddCommGroup X] {P : Finset I} {x y : Bits I}

variable {Y : Type} [Fintype I] [Fintype Y] {U : Finset Y} {C : Code I X}
variable {u : Y → Batch X} {d : ℕ} {a b : Bits Y}

abbrev Reg (X : Type) := (𝔽 × X) × Addr X

def store (p : 𝔽 × X) (t : 𝔽 × Batch X) : Reg X :=
  ((p.1 + t.1,p.2),lookup t.2 p.2)

def accumulate (w : I → X) (u : Y → Batch X) (r : Reg X) (j : I ⊕ Y) (bit : Bool) : Reg X :=
  if bit then
    match j with
    | .inl i => (r.1 + withParity w i,r.2)
    | .inr y => ((r.1.1 + 1,r.1.2),r.2 + lookup (u y) r.1.2)
  else r

def atBit (w : I → X) (u : Y → Batch X) (z : Bits (I ⊕ Y)) (r : Reg X) (j : I ⊕ Y) :=
  accumulate w u r j (z j)

omit [Fintype Y] in
theorem data_pass (w : I → X) (u : Y → Batch X) (z : Bits (I ⊕ Y)) :
    ((univ : Finset I).toList.map Sum.inl).foldl (atBit w u z) 0 =
      (sumBits (withParity w) univ (z ∘ Sum.inl),0) := by
  apply all_sites Sum.inl (atBit w u z) (fun p => (p,0)) (withParity w) (z ∘ Sum.inl)
  intro i p
  cases h : z (.inl i) <;> simp [atBit,accumulate,h]

omit [Fintype I] in
theorem address_pass (w : I → X) (u : Y → Batch X) (z : Bits (I ⊕ Y)) (p : 𝔽 × X) :
    ((univ : Finset Y).toList.map Sum.inr).foldl (atBit w u z) (p,0) =
      store p (sumBits (withParity u) univ (z ∘ Sum.inr)) := by
  have he : store p 0 = (p,0) := by simp [store,lookup]
  rw [← he]
  apply all_sites
  intro i t
  cases h : z (.inr i) <;>
    simp [store,atBit,accumulate,withParity,h,add_assoc,lookup_sum]

theorem register (w : I → X) (u : Y → Batch X) (z : Bits (I ⊕ Y)) :
    (order I Y).foldl (atBit w u z) 0 =
      store (sumBits (withParity w) univ (z ∘ Sum.inl))
        (sumBits (withParity u) univ (z ∘ Sum.inr)) := by
  rw [order,List.foldl_append,data_pass,address_pass]

end

end Mettapedia.Combinatorics.WitnessRigidity.AddressMix
