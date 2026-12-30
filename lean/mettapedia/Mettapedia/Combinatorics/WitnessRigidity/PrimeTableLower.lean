import Mettapedia.Combinatorics.WitnessRigidity.PrimeTableLayer

/-!
# Almost the full information cost on each retained layer
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrimeTable
open Finset CrossRead AddressMix AliasGrowth ResidualMemory SkipProgram
open scoped Classical

noncomputable section

variable {I X : Type} [AddCommGroup X] [Fintype I] {C : Code I X} {P : Finset I}
variable {p : ℕ} {x y : Bits I}

variable {Y : Type} [Fintype Y] {U : Finset Y} {a b : Bits Y}
variable {u : Y → Table p X} {ι : X ↪ ZMod p}

variable {Q : Type} {M : Machine (I ⊕ Y) Q} {t s k : ℕ} {v w : Bits (I ⊕ Y)}

variable [NeZero p] [Fintype X]

theorem lower [Fintype Q] (hm : Wins M = test C ι u) (hf : Free M)
    (h : Rich u k) (hz : ∀ i, C.weight i ≠ 0) {n : ℕ} (hn : 2*k+n ≤ Fintype.card Y) :
    (p-1) * p^2 * n * 2^Fintype.card I ≤ Fintype.card Q * p := by
  have hh := (layers hm hf h hz hn).trans
    (Nat.mul_le_mul_right _ (AliasGrowth.free_count hf _))
  simp only [Ticket,Bits,Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,
    Fintype.card_bool,Fintype.card_sum,pow_add] at hh
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2 ^ Fintype.card Y by positivity)
  calc
    _ = (p-1) * p^2 * (n * (2^Fintype.card I * 2^Fintype.card Y)) := by ring
    _ ≤ _ := hh.trans_eq (mul_assoc ..).symm

theorem bank_bound (hm : Wins M = test C ι u) (h : Rich u k)
    (hz : ∀ i, C.weight i ≠ 0) {n : ℕ} (hn : 2*k+n ≤ Fintype.card Y)
    (t : Fintype (bank M)) :
    (p-1) * p^2 * n * 2^Fintype.card I ≤ @Fintype.card (bank M) t * p := by
  obtain ⟨P,_,hp,he⟩ := ResidualMemory.compile M
  exact lower (he.trans hm) hp h hz hn

end

end Mettapedia.Combinatorics.WitnessRigidity.PrimeTable
