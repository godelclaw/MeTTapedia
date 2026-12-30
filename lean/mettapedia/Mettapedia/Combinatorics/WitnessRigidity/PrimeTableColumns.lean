import Mettapedia.Combinatorics.WitnessRigidity.PrimeTableLower

/-!
# The explicit Vandermonde list realizes the required address distribution
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrimeTable
open Finset CrossRead AddressMix
open scoped Classical

noncomputable section

variable {p : ℕ} [Fact p.Prime] {X : Type} [Fintype X]

abbrev Rank (X : Type) [Fintype X] := Fin (Fintype.card X+1)

def margin (p q : ℕ) := (q+2) * WalkMix.width p

def indices (X : Type) [Fintype X] : Option X ≃ Rank X :=
  let e : Option X ≃ Rank X := Fintype.equivOfCardEq (by simp [Rank])
  e.trans (Equiv.swap (e none) 0)

theorem base (X : Type) [Fintype X] : indices X none = 0 := by simp [indices]

def convert (X : Type) [Fintype X] (p : ℕ) : (Rank X → ZMod p) ≃ Table p X where
  toFun t i := t (indices X i)
  invFun t i := t ((indices X).symm i)
  left_inv t := by funext i;simp
  right_inv t := by funext i;simp

def columns (X : Type) [Fintype X] (y : WalkMix.Positions p) : Table p X :=
  convert X p (WalkMix.columns (Fintype.card X+1) y)

theorem convert_sum (X : Type) [Fintype X] (U : Finset (WalkMix.Positions p))
    (a : Bits (WalkMix.Positions p)) :
    sumBits (columns X) U a =
      convert X p (sumBits (WalkMix.columns (Fintype.card X+1)) U a) := by
  funext j
  change _ = sumBits (WalkMix.columns (Fintype.card X+1)) U a (indices X j)
  simp only [sumBits,Finset.sum_apply]
  apply sum_congr rfl
  intro i _
  cases a i <;> rfl

theorem rich (hp : 3 < p) (hq : Fintype.card X < p) :
    Rich (columns X (p := p)) (margin p (Fintype.card X)) := by
  refine ⟨hp,?_,?_⟩
  · intro j
    change WalkMix.powers (Fintype.card X+1) j.1 (indices X none) ≠ 0
    simp [base,WalkMix.powers]
  intro U hu
  have h := WalkMix.powers_mix (p := p) (d := Fintype.card X+1) hq hu
  exact WalkMix.Near.adapt (h.transport (Equiv.refl _) (convert X p) (sumBits (columns X) U)
    (convert_sum X U))

end

end Mettapedia.Combinatorics.WitnessRigidity.PrimeTable
