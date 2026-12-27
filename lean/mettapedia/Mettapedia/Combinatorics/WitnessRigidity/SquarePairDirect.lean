import Mettapedia.Combinatorics.WitnessRigidity.SquarePairModel

/-!
# Rank additivity for square blocks of different sizes
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SquarePair
open Finset Matrix SubsetTest ResidualKernel
open scoped Classical

variable {K V A D : Type*} [Field K] [Fintype V] [DecidableEq V]
  [CommRing A] [Algebra K A] [Fintype D] [DecidableEq D] {t : ℕ}

variable {I : Type*} [Fintype I] [DecidableEq I] {U : I → Type*} [∀ i, Fintype (U i)]

theorem units [∀ i, DecidableEq (U i)] {M : ∀ i, Matrix (U i) (U i) K}
    (h : ∀ i, IsUnit (M i)) : IsUnit (blockDiagonal' M) := by
  let A : ∀ i, Matrix (U i) (U i) K := fun i => ↑(h i).unit⁻¹
  have inv : IsUnit M := by
    refine ⟨⟨M,A,?_,?_⟩,rfl⟩
    · funext i
      exact (h i).unit.val_inv
    funext i
    exact (h i).unit.inv_val
  exact inv.map (blockDiagonal'RingHom U K)

def partition (w : ∀ i, U i → K) :
    {z : Sigma U // w z.1 z.2 ≠ 0} ≃ Σ i, {j : U i // w i j ≠ 0} where
  toFun z := ⟨z.val.1,z.val.2,z.property⟩
  invFun z := ⟨⟨z.1,z.2.val⟩,z.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem direct (M : ∀ i, Matrix (U i) (U i) K) :
    (blockDiagonal' M).rank = ∑ i, (M i).rank := by
  classical
  choose L R w l r h using fun i => TestTensor.normal (M i)
  rw [← TestTensor.scale _ _ _ (units l) (units r),← blockDiagonal'_mul,
    ← blockDiagonal'_mul,show (fun i => L i * M i * R i) = (fun i => diagonal (w i))
      from funext h,blockDiagonal'_diagonal,rank_diagonal,Fintype.card_congr (partition w),
    Fintype.card_sigma]
  refine sum_congr rfl fun i _ => ?_
  rw [← TestTensor.scale _ (M i) _ (l i) (r i),h,rank_diagonal]

end Mettapedia.Combinatorics.WitnessRigidity.SquarePair
