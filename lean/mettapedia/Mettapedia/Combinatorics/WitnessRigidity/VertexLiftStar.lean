import Mettapedia.Combinatorics.WitnessRigidity.VertexLiftScores

/-!
# All projections of the selector triples are tested

The local price depends on the slope. A fixed triple costs 288 in
total. Some projections with four rows reach the full 384.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.VertexLift
open Finset SignedSearch ClauseLift
open scoped Classical

noncomputable section

def good (i : U) (j : E) := even (j.2 ^^^ (i &&& j.1)) = true

def fee (s : U) : ℤ := if s = 7 then 24 else if s = 3 ∨ s = 5 ∨ s = 6 then 16 else 0

def every (a : U → Bool) :=
  a 0 && a 1 && a 2 && a 3 && a 4 && a 5 && a 6 && a 7

theorem every_iff (a : U → Bool) : every a = true ↔ ∀ i, a i = true := by
  simp only [U,every,Bool.and_eq_true,Fin.forall_fin_succ,Fin.forall_fin_zero,and_true,and_assoc]
  rfl

def check (a : U → Bool) :=
  (oct fun i => if a i then 1 else 0) *
    oct fun s => oct fun b =>
      if every (fun i => !a i || even (b ^^^ (i &&& s))) then fee s else 0

theorem all_projections : ∀ b c d e f g h i : Bool, check (bits b c d e f g h i) ≤ 384 := by
  decide +kernel

theorem star_bound (A : Finset U) : charge good (fun j => fee j.1) A ≤ 384 := by
  let a := fun x => decide (x ∈ A)
  have e : bits (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7) = a := by
    funext x
    fin_cases x <;> rfl
  have t := all_projections (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7)
  rw [e,check] at t
  have c : oct (fun i => if a i then 1 else 0) = (A.card : ℤ) := by
    rw [← eight]
    simp [a]
  have z (s b) : every (fun i => !a i || even (b ^^^ (i &&& s))) = true ↔
      ∀ i ∈ A, good i (s,b) := by
    rw [every_iff]
    simp only [a,good,Bool.or_eq_true,Bool.not_eq_true',decide_eq_false_iff_not]
    exact forall_congr' fun i => or_iff_not_imp_left.trans (by simp)
  rw [charge,Fintype.sum_prod_type]
  simp_rw [eight]
  simpa only [c,z] using t

end

end Mettapedia.Combinatorics.WitnessRigidity.VertexLift
