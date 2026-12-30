import Mathlib.NumberTheory.PrimesCongruentOne
import Mettapedia.Combinatorics.WitnessRigidity.ArrayDesignSpectrum

/-!
# Arbitrarily large fields for any fixed number of required classes
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayDesign
open Finset
open scoped Classical

noncomputable section

variable {F I J : Type} [Field F] [Fintype F]
variable {A C T U : Finset F} {x y a b u t : F}
variable {p q r n m d e k l v : ℕ} {S : Finset I}


theorem primes (he : 0 < e) (n : ℕ) :
    ∃ p l : ℕ, Nat.Prime p ∧ n < p ∧ 0 < l ∧ p = e*(2*l)+1 := by
  obtain ⟨p,hp,hq,hr⟩ := Nat.exists_prime_gt_modEq_one (k := 2*e) n (by omega)
  have := hp.one_lt
  obtain ⟨l,hl⟩ := (Nat.modEq_iff_dvd' (show 1 ≤ p by omega)).mp hr.symm
  rw [show 2*e*l = e*(2*l) by ring] at hl
  refine ⟨p,l,hp,hq,?_,by omega⟩
  by_contra! h
  rw [show l = 0 by omega] at hl
  simp at hl
  omega

theorem wheels (he : 0 < e) (hl : 0 < l) (hp : Fintype.card F = e*(2*l)+1) :
    ∃ g : F, Wheel e l g := by
  obtain ⟨u,hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
  refine ⟨u,he,hl,Units.ne_zero u,hp,?_⟩
  rw [orderOf_units,hu,Nat.card_eq_fintype_card,Fintype.card_units,hp,Nat.add_sub_cancel]

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayDesign
