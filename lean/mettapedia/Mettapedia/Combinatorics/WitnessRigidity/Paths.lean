import Mettapedia.Combinatorics.WitnessRigidity.Systematic
import Mettapedia.Combinatorics.WitnessRigidity.Compile

/-!
# Splitting a parity into two observed bits

Replace each test t(x) by a fresh bit u and the bit u+t(x). All
message bits and fresh bits are retained. The result is a systematic
code even if the original list of tests contained duplicates.
The construction is the series operation for cut indicators.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Binary

variable {I J H : Type*} [Fintype I] [Fintype J] [Fintype H]
  [DecidableEq I] [DecidableEq J] [DecidableEq H]

abbrev B := ZMod 2

abbrev Message (I H : Type*) := I ⊕ H
abbrev Positions (I J H : Type*) := (I ⊕ J) ⊕ (H × Bool)

def position : Message I H → Positions I J H
  | .inl i => .inl (.inl i)
  | .inr h => .inr (h,false)

def base (d : J → Finset I → B) (x : Finset I) : I ⊕ J → B
  | .inl i => bit B i x
  | .inr j => d j x

def row (d : J → Finset I → B) (t : H → Finset I → B)
    (z : Finset (Message I H)) : Positions I J H → B
  | .inl j => base d z.toLeft j
  | .inr (h,false) => bit B h z.toRight
  | .inr (h,true) => bit B h z.toRight + t h z.toLeft

def expand (d : J → Finset I → B) (t : H → Finset I → B) (z : Finset (Message I H)) :=
  univ.filter fun j => row d t z j = 1

variable {d : J → Finset I → B} {t : H → Finset I → B}

theorem dichotomy (a : B) : a = 0 ∨ a = 1 := by revert a; decide

theorem read (z : Finset (Message I H)) (j : Positions I J H) :
    bit B j (expand d t z) = row d t z j := by
  rcases dichotomy (row d t z j) with he|he <;> simp [expand,bit,he]

omit [Fintype I] [Fintype H] in
theorem left_bits : AffineBits B (Finset.toLeft : Finset (Message I H) → Finset I) := by
  intro i
  have he (z : Finset (Message I H)) : bit B i z.toLeft = bit B (.inl i) z := by simp [bit]
  simp_rw [he]
  exact LinearForm.bit B _

omit [Fintype I] [Fintype H] in
theorem right_bits : AffineBits B (Finset.toRight : Finset (Message I H) → Finset H) := by
  intro i
  have he (z : Finset (Message I H)) : bit B i z.toRight = bit B (.inr i) z := by simp [bit]
  simp_rw [he]
  exact LinearForm.bit B _

theorem systematic (hd : ∀ j, LinearForm (d j)) (ht : ∀ h, LinearForm (t h)) :
    Systematic B position (expand d t) := by
  constructor
  · intro j
    simp_rw [read]
    rcases j with (i|j)|⟨h,_|_⟩
    · exact left_bits i
    · exact (hd j).comp left_bits
    · exact right_bits h
    · exact (right_bits h).add ((ht h).comp left_bits)
  · rintro (i|h) x <;> simp [position,expand,row,base,bit]

theorem anchor (hd : ∀ j, d j ∅ = 0) (ht : ∀ h, t h ∅ = 0) :
    expand d t ∅ = ∅ := by
  apply ext_bit (K := B)
  intro j
  rw [read]
  have he : (∅ : Finset (Message I H)).toLeft = ∅ := by ext; simp
  rcases j with (i|j)|⟨h,_|_⟩ <;> simp [row,base,bit,he,hd,ht]

theorem dimensions (I J H : Type*) [Fintype I] [Fintype J] [Fintype H] :
    Fintype.card (Message I H) = Fintype.card I + Fintype.card H ∧
    Fintype.card (Positions I J H) = Fintype.card I + Fintype.card J + 2 * Fintype.card H := by
  simp [Message,Positions,Fintype.card_sum,Fintype.card_prod,mul_comm]

end Binary

end Mettapedia.Combinatorics.WitnessRigidity
