import Mettapedia.Combinatorics.WitnessRigidity.BooleanEndpointEndpoint

/-!
# The full list in characteristic two and a finite criterion in every other characteristic
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BooleanEndpoint
open Finset Matrix PrimitiveRows WideMinors GenericCompletion LaminarMinors AssignmentTrace TightWeights DisjointCosets SharpPairs
open scoped Classical

variable {r a : ℕ} {σ K J I : Type*}

variable [Field K] {m n : ℕ}

variable {j : Fin r → Fin (r+1)}

theorem ordinary (two : (2 : K) ≠ 0) (inj : Function.Injective j) :
    Realized K a j ↔ a = 0 ∨ (a = 1 ∧ 1 ≤ r) ∨
      (2 ≤ a ∧ a < r ∧ Cube K a r) ∨ (3 ≤ r ∧ a = r) := by
  rw [pairs inj,endpoint]
  constructor
  · rintro (eq | ⟨pos,lt,h⟩ | ⟨pos,eq,one|⟨large,_⟩⟩)
    · exact .inl eq
    · by_cases mid : 2 ≤ a
      · exact .inr (.inr (.inl ⟨mid,lt,h⟩))
      exact .inr (.inl ⟨by omega,by omega⟩)
    · exact .inr (.inl ⟨by omega,by omega⟩)
    exact .inr (.inr (.inr ⟨large,eq⟩))
  rintro (eq | ⟨rfl,le⟩ | ⟨mid,lt,h⟩ | ⟨large,eq⟩)
  · exact .inl eq
  · rcases le.eq_or_lt with rfl | lt
    · exact .inr (.inr ⟨by decide,rfl,.inl rfl⟩)
    exact .inr (.inl ⟨by decide,lt,height_one _ _⟩)
  · exact .inr (.inl ⟨by omega,lt,h⟩)
  exact .inr (.inr ⟨by omega,eq,.inr ⟨large,.inl two⟩⟩)

theorem exceptional (two : (2 : K) = 0) (inj : Function.Injective j) :
    Realized K a j ↔ a = 0 ∨ (a = 1 ∧ 1 ≤ r) ∨
      (3 ≤ a ∧ Odd a ∧ (r = a ∨ r = a+1)) := by
  rw [pairs inj]
  by_cases mid : 2 ≤ a
  swap
  · interval_cases a
    · simp
    by_cases h : r = 1
    · simp [h,height_one]
    simp [height_one,Ne.symm h]
    omega
  have large (odd : Odd a) : 3 ≤ a := by
    obtain ⟨k,hk⟩ := odd
    omega
  constructor
  · rintro (eq | ⟨_,lt,h⟩ | ⟨_,rfl,h⟩)
    · exact .inl eq
    · obtain ⟨eq,odd⟩ := (binary_wide two mid lt).mp h
      exact .inr (.inr ⟨large odd,odd,.inr eq⟩)
    obtain ⟨_,odd⟩ := (binary_wide two mid (by omega)).mp h
    exact .inr (.inr ⟨large odd,odd,.inl rfl⟩)
  rintro (eq | ⟨eq,_⟩ | ⟨_,odd,rfl|rfl⟩)
  · exact .inl eq
  · omega
  · exact .inr (.inr ⟨by omega,rfl,endpoint.mpr (.inr ⟨large odd,.inr odd⟩)⟩)
  exact .inr (.inl ⟨by omega,by omega,endpoint.mpr (.inr ⟨large odd,.inr odd⟩)⟩)

end Mettapedia.Combinatorics.WitnessRigidity.BooleanEndpoint
