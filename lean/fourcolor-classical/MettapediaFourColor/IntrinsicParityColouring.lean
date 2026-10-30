import MettapediaFourColor.SphericalAtomGeometry

/-!
# An intrinsic degree-only criterion for spherical four-colouring

In the supplied spherical triangulation, inspect every maximal induced
piece with no clique separator of size at most three. Each piece larger
than a tetrahedron must have even vertex degrees. No per-piece rotation,
decomposition tree, colouring or reduction history is part of this test.
The ambient geometry supplies the native piece embeddings and cuts.
-/

namespace FourColor.IntrinsicParityColouring

open Mettapedia.GraphTheory.FourColor
open IntrinsicCliqueAtoms IntrinsicEulerianPieces IntrinsicSphericalAssembly

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

def AtomParity : Prop := ∀ s : Finset V, IsMaximalAtom G Finset.univ s →
  4 < s.card → ∀ v, Even ((G.induce (s : Set V)).degree v)

theorem parity_of_recognized (recognized : RecognizedPieces G Finset.univ) : AtomParity G := by
  intro s maximum large
  rcases recognized s maximum with small | ⟨_,_,even⟩
  · omega
  · exact even

theorem recognized (rotation : SimpleGraphDartRotation.Data G)
    (sphere : SphericalSixStarSupply.Sphere G rotation) (parity : AtomParity G) :
    RecognizedPieces G Finset.univ := by
  intro s maximum
  by_cases small : s.card ≤ 4
  · exact Or.inl small
  · have large : 4 < s.card := by omega
    obtain ⟨data,dataSphere⟩ := SphericalAtomGeometry.maximal_sphere G rotation sphere s maximum large
    exact Or.inr ⟨data,dataSphere,parity s maximum large⟩

theorem recognition_iff (rotation : SimpleGraphDartRotation.Data G)
    (sphere : SphericalSixStarSupply.Sphere G rotation) :
    RecognizedPieces G Finset.univ ↔ AtomParity G :=
  ⟨parity_of_recognized G,recognized G rotation sphere⟩

theorem four_colourable (rotation : SimpleGraphDartRotation.Data G)
    (sphere : SphericalSixStarSupply.Sphere G rotation) (parity : AtomParity G) : G.Colorable 4 :=
  IntrinsicEulerianPieces.four_colourable G (recognized G rotation sphere parity)

theorem native_reduction (rotation : SimpleGraphDartRotation.Data G)
    (sphere : SphericalSixStarSupply.Sphere G rotation) (parity : AtomParity G)
    (nonbase : ¬ Base G Finset.univ) : ∃ left right,
      Nonempty (NativeCut G rotation left right) ∧
      RecognizedPieces G left ∧ RecognizedPieces G right :=
  supplied_cut G rotation sphere (recognized G rotation sphere parity) nonbase

end
end FourColor.IntrinsicParityColouring
