import Mettapedia.Combinatorics.WitnessRigidity.PermutationCutsExact

/-!
# Classification of the permanent at scale one over every nontrivial residue ring
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PermutationCuts
open Finset CutChain
open scoped Classical

variable {K I T : Type*} [Field K] [Fintype I] [DecidableEq I] [Fintype T]

noncomputable section

open IntegralPermanent

theorem odd_modulus {m : ℕ} (a : Odd m) (b : m ≠ 1) (n : ℕ) :
    IsLeast {r | Decomposition (1 : ZMod m) (n+1) r} (2^n) := by
  have two : IsUnit (2 : ZMod m) := by
    simpa using (ZMod.isUnit_iff_coprime 2 m).mpr (Nat.coprime_two_left.mpr a)
  refine ⟨unscaled n two,?_⟩
  obtain ⟨p,hp,u⟩ := Nat.exists_prime_and_dvd b
  let : Fact p.Prime := ⟨hp⟩
  exact fun _ e => half_floor (ZMod.castHom u (ZMod p)) (by rw [map_one]; exact one_ne_zero) e

theorem modulus {m : ℕ} (b : m ≠ 1) (n : ℕ) :
    IsLeast {r | Decomposition (1 : ZMod m) (n+1) r}
      (if 2 ∣ m then 2^(n+1)-(n+1) else 2^n) := by
  split
  next h => exact even_modulus h _
  next h => exact odd_modulus (by rw [Nat.odd_iff]; omega) b _

theorem eight_three : IsLeast {r | Decomposition (1 : ZMod 8) 3 r} 5 :=
  even_modulus (by decide) 3

theorem nine_three : IsLeast {r | Decomposition (1 : ZMod 9) 3 r} 4 :=
  odd_modulus (by decide) (by decide) 2

end

end Mettapedia.Combinatorics.WitnessRigidity.PermutationCuts
