import Mettapedia.Combinatorics.WitnessRigidity.PairReadAdaptive

/-!
# An infinite separation for adaptive ternary affine queries

On 3n pairs of bits the fixed sketch needs exactly 3n trits, while
adaptive queries need at most 2n. Both have arbitrary affine answers
on each transcript. For n = 1 the adaptive bound is exact.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace PairRead

open Observation

open Circuit
variable {J B : Type*} [Fintype J] [DecidableEq J] [Fintype B] [DecidableEq B]

omit [Fintype B] in
theorem pair_formula (b : B) (x : Finset (B × Bool)) :
    answers b x = digit F b true x * digit F b false x := by
  by_cases a : (b,true) ∈ x <;> by_cases k : (b,false) ∈ x <;>
    simp [answers,value,pairSign,digit,a,k]

theorem minimum {n : ℕ} (h : Queries (answers (B := B)) (fun _ => 1) (bits F id)
    Set.univ n) : Fintype.card B ≤ 2*n := by
  have eq : answers (B := B) = target (byRow (L := Bool) (-1:F)) id := by
    funext b x
    rw [pair_formula,row_eval,Fintype.prod_bool]
  rw [eq] at h
  simpa using affine_limit (by decide : (-1:F) ≠ 0) (by decide) h.transfer

theorem adaptive :
    Queries (answers (B := J × Fin 3)) (fun _ => 1) (bits F id)
      Set.univ (2 * Fintype.card J) := by
  let u (j : J) (x : Finset ((J × Fin 3) × Bool)) (b : Fin 3) :=
    digit F (j,b) true x
  have low (j b) : (fun x => u j x b) ∈ power (bits F id) 1 := by
    obtain ⟨g,h,w⟩ := digit_cost (K := F) (j,b) true
    change digit F (j,b) true ∈ _
    rwa [← show g = digit F (j,b) true from funext fun x => w x (Set.mem_univ _)]
  rw [← card_univ]
  apply triples univ u low (by intro j x b; unfold u digit; split <;> simp)
  intro U sub eq
  rintro ⟨j,b⟩
  by_cases m : U.Nonempty
  swap
  · exact ⟨_,constant 0,fun _ e => False.elim (m ⟨_,e⟩)⟩
  obtain ⟨x,hx⟩ := m
  have a : Circuit.Fits (bits F id) U 0 (digit F (j,b) true) :=
    ⟨_,constant (u j x b),fun y hy => congrFun (eq j (mem_univ _) x hx y hy) b⟩
  obtain ⟨g,h,t⟩ := digit_cost (K := F) (j,b) false
  have z : Circuit.Fits (bits F id) U 1 (digit F (j,b) false) :=
    ⟨_,h,fun y hy => t y (sub hy)⟩
  exact (a.mul z).congr fun y _ => (pair_formula _ _).symm

theorem first_iff {n : ℕ} :
    Queries (answers (B := Unit × Fin 3)) (fun _ => 1) (bits F id)
      Set.univ n ↔ 2 ≤ n := by
  constructor
  · intro h
    have := minimum h
    simp at this
    omega
  intro le
  exact .relax (by simpa using le) adaptive

end PairRead
end Mettapedia.Combinatorics.WitnessRigidity
