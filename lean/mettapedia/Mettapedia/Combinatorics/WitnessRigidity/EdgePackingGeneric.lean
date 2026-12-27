import Mettapedia.Combinatorics.WitnessRigidity.EdgePackingEdges
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.Localization.FractionRing

/-!
# One shared matrix of independent edge variables
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.EdgePacking
open Matrix Finset

open Equiv
variable {K I L V : Type*} [Field K] [Fintype I] [DecidableEq I]
  [Fintype L] [DecidableEq L] [Fintype V] [DecidableEq V]

abbrev Polys (V : Type*) := MvPolynomial (V × V) ℚ
abbrev RationalFunctions (V : Type*) := FractionRing (Polys V)

noncomputable def variableEdge (a b : V) : RationalFunctions V :=
  algebraMap (Polys V) (RationalFunctions V) (MvPolynomial.X (a,b))

omit [Fintype V] in
theorem generic : Regular (variableEdge (V := V)) := by
  let f := algebraMap (Polys V) (RationalFunctions V)
  have inj := IsFractionRing.injective (Polys V) (RationalFunctions V)
  constructor
  · intro a b eq
    exact MvPolynomial.X_ne_zero (R := ℚ) (a,b) (inj (eq.trans (map_zero f).symm))
  intro a b c d ne diff eq
  unfold variableEdge at eq
  rw [← map_mul,← map_mul] at eq
  let w : V × V → ℚ := fun z => if z = (a,d) then 0 else 1
  have wrong := congrArg (MvPolynomial.eval w) (inj eq)
  simp [w,ne.symm,diff] at wrong

theorem generic_ranks (P : Layout I L V) (shape : ∀ i, P.Rect i) :
    (P.edges variableEdge).rank = 4 ^ Fintype.card I ∧ P.signs.rank = 6 ^ Fintype.card I :=
  ⟨P.edges_rank _ shape generic,P.sign_rank⟩

end Mettapedia.Combinatorics.WitnessRigidity.EdgePacking
