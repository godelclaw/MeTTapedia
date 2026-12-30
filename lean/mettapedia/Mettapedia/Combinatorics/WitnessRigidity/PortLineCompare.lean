import Mettapedia.Combinatorics.WitnessRigidity.PortLineReadout

/-!
# Three levels of equality tests built from two-input conjunctions
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PortLine
open Finset CrossRead SkipLaw SkipTrace SkipEdge SkipLoad RereadGap TripleCNF
open scoped Classical

noncomputable section

open scoped BigOperators

variable {I : Type} {m : ℕ} {s : Slots I I m}

variable {z : Bits (Site I m)} {i : I} {a b : Bool}

def pairRows (i : I) (a b : Bool) (p : PairBits) : Grid (Site I m) (Fin 3) :=
  meet (pairAt i a b p) (bitAt i (a,b,false),p false) (bitAt i (a,b,true),p true)

def halfRows (i : I) (a : Bool) (p : Half) : Grid (Site I m) (Fin 3) :=
  meet (halfAt i a p) (pairAt i a false (firstBit p false),true)
    (pairAt i a true (firstBit p true),true)

def byteRows (i : I) (p : Byte) : Grid (Site I m) (Fin 3) :=
  meet (byteAt i p) (halfAt i false (firstBit p false),true)
    (halfAt i true (firstBit p true),true)

def Decodes (z : Bits (Site I m)) :=
  (∀ i a b p, models (pairRows i a b p) z) ∧
  (∀ i a p, models (halfRows i a p) z) ∧
  (∀ i p, models (byteRows i p) z)

theorem pair_eq (h : Decodes z) (i : I) (a b : Bool) (p : PairBits) :
    z (pairAt i a b p) = true ↔ firstBit (firstBit (data z i) a) b = p := by
  rw [pairs]
  exact (meet_iff ..).mp (h.1 i a b p)

theorem half_eq (h : Decodes z) (i : I) (a : Bool) (p : Half) :
    z (halfAt i a p) = true ↔ firstBit (data z i) a = p := by
  rw [split_pair]
  have he := (meet_iff ..).mp (h.2.1 i a p)
  exact he.trans (and_congr (pair_eq h i a false _) (pair_eq h i a true _))

theorem byte_eq (h : Decodes z) (i : I) (p : Byte) :
    z (byteAt i p) = true ↔ data z i = p := by
  rw [split_pair]
  have he := (meet_iff ..).mp (h.2.2 i p)
  exact he.trans (and_congr (half_eq h i false _) (half_eq h i true _))

theorem wire_decodes (s : Slots I I m) (y : I → Byte) : Decodes (wire s y) := by
  refine ⟨fun i a b p => ?_,fun i a p => ?_,fun i p => ?_⟩
  · rw [pairRows,meet_iff]
    change decide (firstBit (firstBit (y i) a) b = p) = true ↔ _
    rw [decide_eq_true_iff,pairs]
    rfl
  · simp only [halfRows,meet_iff,holds,wire,halfAt,pairAt,decide_eq_true_iff]
    exact split_pair
  · simp only [byteRows,meet_iff,holds,wire,byteAt,halfAt,decide_eq_true_iff]
    exact split_pair

end

end Mettapedia.Combinatorics.WitnessRigidity.PortLine
