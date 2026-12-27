import Mettapedia.Combinatorics.WitnessRigidity.ResidualKernelCoordinates

/-!
# The number of uncovered subsets bounds the rank at every specialization
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ResidualKernel
open Matrix Finset EdgeRank SubsetTest Equiv
open scoped Classical

variable {K V D R : Type*} [Field K] [Fintype V] [DecidableEq V] [Fintype D]
  [DecidableEq D] [CommRing R] {p t d : ℕ}

variable (B : D → V → K) (H : D → Finset V)

theorem bound {W : Type*} [Fintype W] (c : W → Slice V t) (inj : Function.Injective c)
    (a : W → D) (size : Fintype.card V = 2*t+Fintype.card D)
    (card : ∀ i, (H i).card + 1 = p) (inside : ∀ w, H (a w) ⊆ (c w).val) (zero : (p : K) = 0) :
    (matrix t B).rank + Fintype.card W ≤ (Fintype.card V).choose t := by
  let X := fun i j => (MvPolynomial.X (i,j) : MvPolynomial (D × V) K)
  let g := algebraMap (MvPolynomial (D × V) K) (FractionRing (MvPolynomial (D × V) K))
  let f := MvPolynomial.eval (Function.uncurry B)
  let k := MvPolynomial.eval (fun e : D × V => onSet K (H e.1) e.2)
  have no : (p : MvPolynomial (D × V) K) = 0 := by
    simpa using congrArg (MvPolynomial.C (σ := D × V)) zero
  have spec (i : D) : k ∘ X i = onSet K (H i) := by funext x; simp [k,X]
  have h := rank_sum_id (cancellation H c a X size card inside no) g
    (IsFractionRing.injective _ _) f k c (separates H c a inj inside X k spec)
  rw [map_matrix,SubsetTest.size] at h
  simpa [f,X] using h

def Covered (J : Slice V t) := ∃ i, H i ⊆ J.val

theorem cover (size : Fintype.card V = 2*t+Fintype.card D)
    (card : ∀ i, (H i).card + 1 = p) (zero : (p : K) = 0) :
    (matrix t B).rank ≤ Fintype.card {J : Slice V t // ¬ Covered H J} := by
  let W := {J : Slice V t // Covered H J}
  choose a ha using fun J : W => J.property
  have h := bound B H (fun J : W => J.val) Subtype.val_injective a size card ha zero
  rw [Fintype.card_subtype_compl (Covered H),SubsetTest.size]
  exact Nat.le_sub_of_add_le h

theorem distinct (size : Fintype.card V = 2*t+Fintype.card D)
    (a : D ↪ Slice V t) (zero : ((t+1 : ℕ) : K) = 0) :
    (matrix t B).rank + Fintype.card D ≤ (Fintype.card V).choose t :=
  bound B (fun i => (a i).val) a a.injective id size
    (fun i => by rw [(a i).property]) (fun i => Subset.rfl) zero

end Mettapedia.Combinatorics.WitnessRigidity.ResidualKernel
