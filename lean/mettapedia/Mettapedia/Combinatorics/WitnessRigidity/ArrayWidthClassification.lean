import Mettapedia.Combinatorics.WitnessRigidity.ArrayWidthOutside

/-!
# All positive codimensions in characteristic two
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayWidth
open Finset Matrix WideMinors GenericCompletion SharpPairs DisjointCosets ReachableRows BooleanEndpoint
open scoped Classical

variable {K J : Type*} {r a n : ℕ}

variable [Field K] {j : Fin r → Fin n}

theorem narrow (two : (2:K) = 0) (wide : r < n) (inj : Function.Injective j) (mid : 2 ≤ a)
    (h : Realized K a j) : n = r+1 := by
  have test := (equivalence (by simpa)).mp h
  rcases test.1.eq_or_lt with rfl | lt
  · have full := (SharpPairs.endpoint wide inj (by omega)).mp h
    exact ((binary_wide two mid wide).mp full).1
  obtain ⟨eq,odd⟩ := (binary_wide two mid lt).mp (SharpPairs.cube (by omega) test)
  have large : 3 ≤ a := by
    obtain ⟨k,hk⟩ := odd
    omega
  subst r
  have := single two large test
  omega

theorem ones (K : Type*) [Field K] (pos : 0 < r) (inj : Function.Injective j) :
    ArrayTest K 1 j := by
  let B : Table 1 (Fin n) K := Matrix.of fun _ _ => 1
  refine ⟨pos,inj,B,fun _ => ⟨0,rfl⟩,fun _ _ => .inr rfl,?_,?_⟩
  · intro l _; simp [minors,B]
  intro l _
  exact ⟨Fin.castLE pos,Fin.castLE_injective _,by simp [minors,B]⟩

theorem classification (two : (2:K) = 0) (wide : r < n) (inj : Function.Injective j) :
    Realized K a j ↔ a = 0 ∨ (a = 1 ∧ 1 ≤ r) ∨
      (n = r+1 ∧ 3 ≤ a ∧ Odd a ∧ (r = a ∨ r = a+1)) := by
  by_cases eq : n = r+1
  · subst n
    simpa only [true_and] using exceptional two inj (a := a)
  have iff := equivalence (K := K) (j := j) (a := a) (by simpa)
  constructor
  · intro h
    have small : a < 2 := lt_of_not_ge (fun mid => eq (narrow two wide inj mid h))
    have := (iff.mp h).1
    exact or_iff_not_imp_left.mpr fun ne => .inl ⟨by omega,by omega⟩
  rintro (rfl | ⟨rfl,pos⟩ | ⟨bad,_⟩)
  · exact iff.mpr (empty _ inj)
  · exact iff.mpr (ArrayWidth.ones _ pos inj)
  exact (eq bad).elim

end Mettapedia.Combinatorics.WitnessRigidity.ArrayWidth
