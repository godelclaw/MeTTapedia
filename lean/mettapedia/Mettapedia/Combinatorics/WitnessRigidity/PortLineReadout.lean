import Mettapedia.Combinatorics.WitnessRigidity.PortLineTest

/-!
# A fixed code for all local equality tests and all parity prefixes
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PortLine
open Finset CrossRead SkipLaw SkipTrace SkipEdge SkipLoad RereadGap TripleCNF
open scoped Classical

noncomputable section

open scoped BigOperators

variable {I : Type} {m : ℕ} {s : Slots I I m}

abbrev Addr := Bool × Bool × Bool
abbrev Byte := Bits Addr
abbrev Half := Bits (Bool × Bool)
abbrev PairBits := Bits Bool
abbrev Cell (m : ℕ) :=
  Addr ⊕ (Addr × Fin (m+1)) ⊕ (Bool × Bool × PairBits) ⊕ (Bool × Half) ⊕ Byte
abbrev Site (I : Type) (m : ℕ) := Option (I × Cell m)

def bitAt (i : I) (a : Addr) : Site I m := some (i,.inl a)
def prefixAt (i : I) (a : Addr) (k : Fin (m+1)) : Site I m := some (i,.inr (.inl (a,k)))
def pairAt (i : I) (a b : Bool) (p : PairBits) : Site I m :=
  some (i,.inr (.inr (.inl (a,b,p))))
def halfAt (i : I) (a : Bool) (p : Half) : Site I m :=
  some (i,.inr (.inr (.inr (.inl (a,p)))))
def byteAt (i : I) (p : Byte) : Site I m :=
  some (i,.inr (.inr (.inr (.inr p))))

def firstBit {Y : Type} (x : Bits (Bool × Y)) (a : Bool) : Bits Y := fun b => x (a,b)

def wire (s : Slots I I m) (y : I → Byte) : Bits (Site I m)
  | none => true
  | some (i,.inl a) => y i a
  | some (i,.inr (.inl (a,k))) => parity (word s (fun j => y j a) i) k
  | some (i,.inr (.inr (.inl (a,b,p)))) => decide (firstBit (firstBit (y i) a) b = p)
  | some (i,.inr (.inr (.inr (.inl (a,p))))) => decide (firstBit (y i) a = p)
  | some (i,.inr (.inr (.inr (.inr p)))) => decide (y i = p)

def data (y : Bits (Site I m)) (i : I) (a : Addr) := y (bitAt i a)

theorem data_wire (s : Slots I I m) (y : I → Byte) : data (wire s y) = y := rfl

theorem wire_injective (s : Slots I I m) : Function.Injective (wire s) :=
  Function.LeftInverse.injective (data_wire s)

theorem split_pair {Y : Type} {p q : Bits (Bool × Y)} :
    p = q ↔ firstBit p false = firstBit q false ∧ firstBit p true = firstBit q true := by
  constructor
  · rintro rfl; simp
  rintro ⟨hl,hr⟩
  funext ⟨a,b⟩
  cases a
  · exact congrFun hl b
  exact congrFun hr b

theorem pairs {p q : PairBits} :
    p = q ↔ p false = q false ∧ p true = q true := by simp [funext_iff]

theorem site_count (I : Type) [Fintype I] (m : ℕ) :
    Fintype.card (Site I m) = 1 + Fintype.card I * (320 + 8*m) := by
  simp only [Site,Cell,Byte,Half,PairBits,Addr,Bits,Fintype.card_option,Fintype.card_sum,
    Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
  ring

end

end Mettapedia.Combinatorics.WitnessRigidity.PortLine
