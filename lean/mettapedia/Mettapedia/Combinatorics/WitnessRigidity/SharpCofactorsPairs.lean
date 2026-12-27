import Mettapedia.Combinatorics.WitnessRigidity.SharpCofactorsPrimitive

/-!
# The primitive cofactor question with arbitrary laminar families and disjoint realizations
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SharpCofactors
open Finset Matrix MvPolynomial PrimitiveRows WideMinors MonomialChart LaminarMinors AssignmentTrace TightWeights DisjointCosets SharpPairs
open scoped Classical

variable {r a : ℕ} {σ K J I : Type*}

variable [Field K] {A : ArrayM r (Poly σ K)} {i : Fin (r+1)}

def Possible (K : Type*) [Field K] (a : ℕ) (i : Fin (r+1)) :=
  ∃ U : GenericCompletion.Labels r (Fin (r+1)) → Set (Cell r),
    Pairwise (fun j k => Disjoint (U j) (U k)) ∧ Laminar U ∧ Rectangles U ∧
    (∀ k, minor (board K U) k ≠ 0) ∧ Hit (board K U) a i

theorem possible : Possible K a i ↔ Realized K a i.succAbove := by
  constructor
  · rintro ⟨U,dis,lam,rect,full,h⟩
    obtain ⟨dim,att⟩ := (hit_iff full).mp h
    exact ⟨U,dis,lam,rect,spark_iff.mpr full,dim,att,i.succAbove,full i⟩
  rintro ⟨U,dis,lam,rect,h,dim,att,_⟩
  exact ⟨U,dis,lam,rect,spark_iff.mp h,(hit_iff (spark_iff.mp h)).mpr ⟨dim,att⟩⟩

theorem disjoint [Fintype σ] {U : σ → Set (Cell r)}
    (lam : Laminar U) (rect : Rectangles U) (full : ∀ k, minor (board K U) k ≠ 0)
    (h : Hit (board K U) a i) : Possible K a i := by
  obtain ⟨dim,att⟩ := (hit_iff full).mp h
  exact possible.mpr (SharpPairs.realize (by simp)
    (to_array lam rect ⟨i.succAbove,full i⟩ (spark_iff.mpr full) dim att))

theorem ordinary (two : (2:K) ≠ 0) :
    Possible K a i ↔ a = 0 ∨ (a = 1 ∧ 1 ≤ r) ∨
      (2 ≤ a ∧ a < r ∧ Cube K a r) ∨ (3 ≤ r ∧ a = r) :=
  possible.trans (BooleanEndpoint.ordinary two Fin.succAbove_right_injective)

theorem rational :
    Possible ℚ a i ↔ a = 0 ∨ (a = 1 ∧ 1 ≤ r) ∨
      (2 ≤ a ∧ a < r ∧ Cube ℚ a r) ∨ (3 ≤ r ∧ a = r) :=
  ordinary (by decide)

theorem exceptional (two : (2:K) = 0) :
    Possible K a i ↔ a = 0 ∨ (a = 1 ∧ 1 ≤ r) ∨
      (3 ≤ a ∧ Odd a ∧ (r = a ∨ r = a+1)) :=
  possible.trans (BooleanEndpoint.exceptional two Fin.succAbove_right_injective)

end Mettapedia.Combinatorics.WitnessRigidity.SharpCofactors
