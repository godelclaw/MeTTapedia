import MettapediaFourColor.IntrinsicEulerianPieces
import MettapediaFourColor.SphericalCliqueSeparators

/-!
# Native cuts for intrinsically recognized spherical assemblies

The selected separator is derived from the graph's maximal atoms. Spherical
geometry forces its interface to be a triangle. Both actual first-return
rotations remain spherical triangulations, both shores retain intrinsic
recognition, and both lose actual darts. Whole-colouring reconstruction uses
one palette permutation on the common triangle.
-/

namespace FourColor.IntrinsicSphericalAssembly

open Mettapedia.GraphTheory.FourColor
open CliqueSeparatorColouring IntrinsicEulerianPieces

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
  (rotation : SimpleGraphDartRotation.Data G)

/-- All topology and descent fields refer to the literal induced shores. -/
structure NativeCut (left right : Finset V) where
  split : Split G Finset.univ left right
  triangle : (left ∩ right).card = 3
  outerLeft : (G.induce (left : Set V)).Dart
  outerRight : (G.induce (right : Set V)).Dart
  sphereLeft : SphericalSixStarSupply.Sphere (G.induce (left : Set V))
    (InducedSphericalRotation.data G rotation left outerLeft)
  sphereRight : SphericalSixStarSupply.Sphere (G.induce (right : Set V))
    (InducedSphericalRotation.data G rotation right outerRight)
  strictLeft : Fintype.card (G.induce (left : Set V)).Dart < Fintype.card G.Dart
  strictRight : Fintype.card (G.induce (right : Set V)).Dart < Fintype.card G.Dart

def cut_of_split (sphere : SphericalSixStarSupply.Sphere G rotation)
    {left right : Finset V} (split : Split G Finset.univ left right) :
    NativeCut G rotation left right := by
  have triangle := SphericalCliqueSeparators.triangle G rotation sphere split
  have neighbours := SphericalTriangleCuts.two_neighbours G rotation sphere
  let dl := Classical.choice (SphericalCliqueSeparators.shore_dart G split neighbours)
  let dr := Classical.choice (SphericalCliqueSeparators.shore_dart G
    (CliqueShoreGeometry.reverse_split G split) neighbours)
  have spheres := SphericalTriangleCuts.shore_spheres G rotation sphere split triangle dl dr
  have incident (v : V) : ∃ w, G.Adj v w := by
    obtain ⟨a,_,edge,_,_⟩ := neighbours v
    exact ⟨a,edge⟩
  exact ⟨split,triangle,dl,dr,spheres.1,spheres.2,
    CliqueShoreGeometry.strict_darts G left (by simpa using split.left_strict) incident,
    CliqueShoreGeometry.strict_darts G right (by simpa using split.right_strict) incident⟩

/-- A non-base input supplies its own native reduction. The caller gives
neither a separator nor a successful construction history. -/
theorem supplied_cut (sphere : SphericalSixStarSupply.Sphere G rotation)
    (recognized : RecognizedPieces G Finset.univ)
    (notBase : ¬ Base G Finset.univ) :
    ∃ left right, Nonempty (NativeCut G rotation left right) ∧
      RecognizedPieces G left ∧ RecognizedPieces G right := by
  obtain ⟨left,right,split,rl,rr⟩ := (base_or_split G recognized).resolve_left notBase
  exact ⟨left,right,⟨cut_of_split G rotation sphere split⟩,rl,rr⟩

/-- The selected native cut consumes any two complete colouring witnesses,
keeping all choices at the shared triangle coupled by one permutation. -/
theorem reconstruct {left right : Finset V} (cut : NativeCut G rotation left right)
    {C : Type*} (a : ColouringOn G left C) (b : ColouringOn G right C) :
    ∃ p : Equiv.Perm C, ∃ c : G.Coloring C,
      (∀ v (hl : v ∈ left), c v = a ⟨v,hl⟩) ∧
      (∀ v (hr : v ∈ right), c v = p (b ⟨v,hr⟩)) := by
  obtain ⟨p,c,ha,hb⟩ := CliqueSeparatorColouring.reconstruct G cut.split a b
  let full : G.Coloring C := SimpleGraph.Coloring.mk
    (fun v => c ⟨v,Finset.mem_univ v⟩) (fun edge => c.valid edge)
  exact ⟨p,full,ha,hb⟩

/-- Colourability and the native reduction alternative are proved together
for the intrinsic class. The colouring proof terminates by strict vertex
descent; every non-base reduction also has strict actual dart descent. -/
theorem colourability_and_reduction
    (sphere : SphericalSixStarSupply.Sphere G rotation)
    (recognized : RecognizedPieces G Finset.univ) :
    G.Colorable 4 ∧ (Base G Finset.univ ∨
      ∃ left right, Nonempty (NativeCut G rotation left right) ∧
        RecognizedPieces G left ∧ RecognizedPieces G right) := by
  refine ⟨four_colourable G recognized,?_⟩
  by_cases base : Base G Finset.univ
  · exact Or.inl base
  · exact Or.inr (supplied_cut G rotation sphere recognized base)

end
end FourColor.IntrinsicSphericalAssembly
