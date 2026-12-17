import Mettapedia.Combinatorics.WitnessRigidity.AdaptiveBits

/-!
# Linear probes versus fixed sketches on disjoint pairs

A fixed linear sketch needs m trits. The full adaptive protocol
uses at most ceil(m log base 3 of 2) + 2. Optimal recovery of the
selected bits and optimal answering of the products are distinct.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Adaptive

open Observation

open Circuit
variable {B : Type*} [Fintype B] [DecidableEq B] {n : ℕ}

theorem upper (size : 2^Fintype.card B ≤ 3^n) :
    Queries (PairRead.answers (B := B)) (fun _ => 1) (bits F id) Set.univ (n+2) := by
  classical
  let D := power (bits F (id : Finset B → _)) 1
  let _ : Fintype D := Fintype.ofFinite _
  have small : #(univ : Finset (Finset B)) ≤ 3^n := by simpa using size
  apply recover (D := D) separates_bits small cheap (fun _ _ => mem_univ _)
  intro U sub eq b
  by_cases m : U.Nonempty
  swap
  · exact ⟨_,constant 0,fun _ e => False.elim (m ⟨_,e⟩)⟩
  obtain ⟨x,hx⟩ := m
  have a : Circuit.Fits (bits F id) U 0 (digit F b true) := by
    refine ⟨_,constant (digit F b true x),fun y hy => ?_⟩
    have e : (b,true) ∈ x ↔ (b,true) ∈ y := by
      simpa [rightBits] using (congrArg (fun z => b ∈ z) (eq x hx y hy)).to_iff
    simp [digit,e]
  obtain ⟨g,h,t⟩ := digit_cost (K := F) b false
  have z : Circuit.Fits (bits F id) U 1 (digit F b false) :=
    ⟨_,h,fun y hy => t y (sub hy)⟩
  exact (a.mul z).congr fun y _ => (PairRead.pair_formula _ _).symm

end Adaptive
end Mettapedia.Combinatorics.WitnessRigidity
