import Mettapedia.Combinatorics.WitnessRigidity.TriadClean

/-!
# Quadratically many sets of three must fail a common correction

Count exceptional unordered site triples, regardless of how many
letters on each such triple remain unrepairable.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Triad

open Lift

open PairShift
variable {I Y Z : Type*} [DecidableEq I] [AddCommGroup Y] [Module F Y]
  [AddCommGroup Z] [Module F Z] {q : Point I Z → Y} {L : I → F → F → Z}
variable [Fintype I] [Module.Finite F Y] [Module.Finite F Z] {E : Z} {B : Finset (Finset I)}

theorem price (h : Quadratic q) (e : q 0 = 0)
    (sound : ∀ p, q p = 0 → Valid p.1 p.2.1)
    (r : Pairs q (vertical I Z E) (fun i => (block L i).mem))
    (three : ∀ t ∈ B, #t = 3)
    (cover : Repairs q (vertical I Z E) (fun i => (block L i).mem) B)
    (d : ℕ) :
    Fintype.card I ≤ finrank F Z + 18 + #(heavy B d) + d ∨
    Fintype.card I ≤ finrank F Z + 3*d+3 := by
  by_cases a : finrank F Z + 16 + (#(heavy B d)+d+2) < Fintype.card I
  · have t := robust h e sound r a
    obtain ⟨D,s,p⟩ := clean_star _ three cover t
    have := star_case _ sound r D p
    right; omega
  left; omega

theorem losses (h : Quadratic q) (e : q 0 = 0)
    (sound : ∀ p, q p = 0 → Valid p.1 p.2.1)
    (r : Pairs q (vertical I Z E) (fun i => (block L i).mem))
    (three : ∀ t ∈ B, #t = 3)
    (cover : Repairs q (vertical I Z E) (fun i => (block L i).mem) B) :
    2 * (Fintype.card I - (finrank F Z + 18))^2 ≤ 27 * #B := by
  let s := Fintype.card I - (finrank F Z + 18)
  let d := s/3
  have t := price h e sound r three cover d
  have count := incidence three d
  by_cases non : 0 < s
  swap
  · rw [show Fintype.card I - (finrank F Z + 18) = 0 by omega]
    simp
  have a : 2*s ≤ 3 * #(heavy B d) := by omega
  have b : s ≤ 3*(d+1) := by omega
  calc
    _ = 2*s*s := by rw [pow_two,← mul_assoc]
    _ ≤ 3 * #(heavy B d) * (3*(d+1)) := Nat.mul_le_mul a b
    _ = 9*(#(heavy B d) * (d+1)) := by ring
    _ ≤ 9 * (3 * #B) := Nat.mul_le_mul_left _ count
    _ = _ := by ring

end Triad
end Mettapedia.Combinatorics.WitnessRigidity
