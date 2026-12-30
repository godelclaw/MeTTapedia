import Mettapedia.Combinatorics.WitnessRigidity.AddressMixLayer

/-!
# A lower bound for every computation, including programs with unlimited reuse
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AddressMix
open Finset CrossRead ResidualMemory SkipProgram
open scoped Classical

noncomputable section

variable {I X : Type} [AddCommGroup X] {P : Finset I} {x y : Bits I}

variable {Y : Type} [Fintype I] [Fintype Y] {U : Finset Y} {C : Code I X}
variable {u : Y → Batch X} {d : ℕ} {a b : Bits Y}

variable {Q : Type} {M : Machine (I ⊕ Y) Q} {t s : ℕ} {v w : Bits (I ⊕ Y)}

variable [Nontrivial X] [Module 𝔽 X] [Fintype X]

theorem lower [Fintype Q] (hm : Wins M = test C u) (hf : Free M)
    (h : Balanced u d) (hd : 0 < d) :
    (25*d+1) * 2^Fintype.card I * Fintype.card X ≤ Fintype.card Q * 2 := by
  have hh := (layers hm hf h hd).trans
    (Nat.mul_le_mul_right _ (AliasGrowth.free_count hf _))
  simp only [Ticket,Bits,Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,
    Fintype.card_bool,Fintype.card_sum,pow_add] at hh
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2 ^ Fintype.card Y by positivity)
  calc
    _ = (25*d+1) * (2^Fintype.card I * 2^Fintype.card Y) * Fintype.card X := by ring
    _ ≤ _ := hh.trans_eq (mul_assoc ..).symm

theorem bank_bound (hm : Wins M = test C u) (h : Balanced u d) (hd : 0 < d) :
    (25*d+1) * 2^Fintype.card I * Fintype.card X ≤ Fintype.card (bank M) * 2 := by
  obtain ⟨P,_,hp,he⟩ := ResidualMemory.compile M
  exact lower (he.trans hm) hp h hd

theorem closed_bound {S : Set (Test (I ⊕ Y))} (hs : Closed S) (ht : test C u ∈ S)
    (h : Balanced u d) (hd : 0 < d) :
    (25*d+1) * 2^Fintype.card I * Fintype.card X ≤ Fintype.card S * 2 := by
  obtain ⟨P,_,hp,he⟩ := hs.free ht
  exact lower he hp h hd

end

end Mettapedia.Combinatorics.WitnessRigidity.AddressMix
