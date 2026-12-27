import Mettapedia.Combinatorics.WitnessRigidity.SubsetTestLower
import Mettapedia.Combinatorics.WitnessRigidity.SubsetTestOptimize

/-!
# An explicit exponential lower bound with optimal uniform prefactor
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SubsetTest
open Matrix Finset EdgeRank Equiv
open scoped Classical

variable {K V : Type*} [Field K] [Fintype V] [DecidableEq V] {t d : ℕ}
variable {T : Type*} [Fintype T]

theorem exponential [CharZero K] (p : Border T (signValue K (Y := V))) :
    16 * 5^Fintype.card V ≤ 25 * 4^Fintype.card V * Fintype.card T :=
  let h := Ratio.admissible (Fintype.card V)
  Ratio.exponential (border h (characteristic_zero h) p)

theorem masks [CharZero K] {A : T → Matrix V V K} {c : T → K} (p : Formula A c) :
    16 * 5^Fintype.card V ≤ 25 * 4^Fintype.card V * Fintype.card T :=
  exponential ((formula_iff _ _).mp p).border

theorem limits [CharZero K] {R F : Type*} [CommRing R] [Field F] {g : R →+* F}
    (inj : Function.Injective g) {f : R →+* K} {u : T → V → V → F} {c : T → F}
    (p : Limit g f (signValue K) u c) :
    16 * 5^Fintype.card V ≤ 25 * 4^Fintype.card V * Fintype.card T :=
  let h := Ratio.admissible (Fintype.card V)
  Ratio.exponential (limit h (characteristic_zero h) inj p)

def small (K : Type*) [Field K] (_ : Unit) : Matrix (Fin 2) (Fin 2) K :=
  !![1, 1; -1, 1]

theorem tiny : Formula (small K) (fun _ => 1) := by
  apply (formula_iff _ _).mpr
  intro p
  have cases : p = Equiv.refl _ ∨ p = Equiv.swap 0 1 := by
    have ne := p.injective.ne (show (0 : Fin 2) ≠ 1 by decide)
    generalize h : p 0 = i
    generalize g : p 1 = j
    fin_cases i <;> fin_cases j
    · exact False.elim (ne (h.trans g.symm))
    · left; apply Equiv.ext; intro i; fin_cases i <;> assumption
    · right; apply Equiv.ext; intro i; fin_cases i <;> simp [h,g]
    · exact False.elim (ne (h.trans g.symm))
  rcases cases with rfl | rfl <;> simp [signValue,product,small,Fin.prod_univ_two]

theorem sharp :
    Formula (small K) (fun _ => 1) ∧
    16 * 5^Fintype.card (Fin 2) = 25 * 4^Fintype.card (Fin 2) * Fintype.card Unit :=
  ⟨tiny,by decide⟩

end Mettapedia.Combinatorics.WitnessRigidity.SubsetTest
