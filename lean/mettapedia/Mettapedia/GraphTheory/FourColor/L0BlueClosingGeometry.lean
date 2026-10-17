import Mettapedia.GraphTheory.FourColor.L0RedClosingColours
import Mettapedia.GraphTheory.FourColor.L0RedClosingSeparation

/-! # Same-source recognition at a blue closing hexagon

The marked cap and the original path force the local stars. In the blue
case their joint rotation readings separate all thirteen vertices by
girth and colour, with no residual vertex identifications.
-/

namespace Mettapedia.GraphTheory.FourColor.L0BlueClosingGeometry

open _root_.SimpleGraph SimpleGraphDartRotation PartialCubicDartSeparation
open GoertzelV24OrbitFaceCurvatureBulk GoertzelV24OrbitFaceTwoSided
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open GoertzelV24OrbitFaceCyclicOrder NestedKempeRegionExchange
open L0RedClosingTrace

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

def colours (d : Slot) : Color :=
  if d.1 = 11 then ![purple,red,blue] d.2
  else if d.1 = 12 then ![purple,blue,red] d.2
  else L0RedClosingTrace.colours d

private theorem unique_red : ∀ x : Color,
    x ≠ 0 → x ≠ purple → x ≠ blue → x = red := by decide +kernel

def terminal (a b : Slot) : Bool :=
  decide (colours a ≠ colours b) || diagram.girthApart a b

private theorem all_separated : ∀ u v : Vertex, u ≠ v → ∀ s : Fin 3,
    diagram.separatesWith terminal 2 (u,0) (v,s) = true := by decide +kernel

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- The same partial geometric trace is injective in the blue reading.
No injective occurrence or later colouring is supplied. -/
theorem vertex_injective (F : Realization diagram G) (paint : G.Dart → Color)
    (read : ∀ d, paint (F.dart d) = colours d)
    (triangles : Realization.TriangleFree (G := G))
    (squares : Realization.FourCycleFree (G := G)) : Function.Injective F.vertex := by
  have sound : ∀ a b, terminal a b = true → F.dart a ≠ F.dart b := by
    intro a b checked
    simp only [terminal,Bool.or_eq_true] at checked
    rcases checked with different | girth
    · intro equal
      exact (of_decide_eq_true different)
        ((read a).symm.trans ((congrArg paint equal).trans (read b)))
    · exact F.girthApart_sound triangles squares girth
  intro u v same
  by_contra ne
  obtain ⟨s,reading⟩ := F.slots_surjective v (F.dart (u,0)) ((F.fst _).trans same)
  exact F.separatesWith_sound terminal sound (all_separated u v ne s) reading.symm

variable (data : Data G) (root : G.Dart)
  (cubic : PhysicalForkCodeFaces.Cubic3 data.toRotationSystem)
local instance blueGeometryEdgeDecidableEq : DecidableEq G.edgeSet := Subtype.instDecidableEq
include cubic

/-- Proper source stars propagate the blue closing reading. Only the
original source colouring and its canonical path readings are used. -/
theorem supplied_colours (C : data.toRotationSystem.EdgeColoring Color)
    (tait : data.toRotationSystem.IsTaitEdgeColoring C)
    (closing : Closings data root)
    (perimeter : ∀ i, reading data root C (L0RedClosingColours.perimeterSlot i) =
      L0WiredCapSource.alternating i)
    (pathBlue : reading data root C (8,2) = blue)
    (pathRed : reading data root C (9,2) = red)
    (lastPort : reading data root C (10,1) = purple)
    (blueEdge : reading data root C (11,2) = blue) :
    ∀ d, reading data root C d = colours d := by
  have reverse (d e : Slot) (known : flip d = some e) :
      reading data root C e = reading data root C d := by
    have same := congrArg (fun d : G.Dart => C (data.toRotationSystem.edgeOf d))
      (dart_flip data root cubic closing d e known)
    exact same.symm.trans (congrArg C (data.toRotationSystem.edge_alpha _))
  have h0 := L0RedClosingColours.star_of_two data root cubic C tait 0 0 2
    (by decide) (perimeter 7) (perimeter 0)
  have h1 := L0RedClosingColours.star_of_two data root cubic C tait 1 0 1 (by decide)
    ((reverse (0,2) (1,0) (by decide)).trans (h0 2)) (perimeter 1)
  have h2 := L0RedClosingColours.star_of_two data root cubic C tait 2 0 1 (by decide)
    ((reverse (1,1) (2,0) (by decide)).trans (h1 1)) (perimeter 2)
  have h4 := L0RedClosingColours.star_of_two data root cubic C tait 4 0 2
    (by decide) (perimeter 3) (perimeter 4)
  have h3 := L0RedClosingColours.star_of_two data root cubic C tait 3 0 1 (by decide)
    ((reverse (2,1) (3,0) (by decide)).trans (h2 1))
    ((reverse (4,0) (3,1) (by decide)).trans (h4 0))
  have h5 := L0RedClosingColours.star_of_two data root cubic C tait 5 0 1 (by decide)
    ((reverse (4,2) (5,0) (by decide)).trans (h4 2)) (perimeter 5)
  have h6 := L0RedClosingColours.star_of_two data root cubic C tait 6 0 1 (by decide)
    ((reverse (5,1) (6,0) (by decide)).trans (h5 1)) (perimeter 6)
  have h7 := L0RedClosingColours.star_of_two data root cubic C tait 7 0 1 (by decide)
    ((reverse (6,1) (7,0) (by decide)).trans (h6 1))
    ((reverse (0,0) (7,1) (by decide)).trans (h0 0))
  have h8 := L0RedClosingColours.star_of_two data root cubic C tait 8 1 2 (by decide)
    ((reverse (1,2) (8,1) (by decide)).trans (h1 2)) pathBlue
  have h9 := L0RedClosingColours.star_of_two data root cubic C tait 9 0 2 (by decide)
    ((reverse (8,2) (9,0) (by decide)).trans (h8 2)) pathRed
  have h10 := L0RedClosingColours.star_of_two data root cubic C tait 10 0 1 (by decide)
    ((reverse (9,2) (10,0) (by decide)).trans (h9 2)) lastPort
  have h11zero : reading data root C (11,0) = purple :=
    (reverse (2,2) (11,0) (by decide)).trans (h2 2)
  have h11one : reading data root C (11,1) = red := by
    apply unique_red _ (tait _)
    · intro same
      exact (by decide : (1 : Fin 3) ≠ 0)
        (L0RedClosingColours.reading_injective data root cubic C 11 (same.trans h11zero.symm))
    · intro same
      exact (by decide : (1 : Fin 3) ≠ 2)
        (L0RedClosingColours.reading_injective data root cubic C 11 (same.trans blueEdge.symm))
  have h12zero : reading data root C (12,0) = purple :=
    (reverse (9,1) (12,0) (by decide)).trans (h9 1)
  have h12one : reading data root C (12,1) = blue :=
    (reverse (11,2) (12,1) (by decide)).trans blueEdge
  have h12two : reading data root C (12,2) = red := by
    apply unique_red _ (tait _)
    · intro same
      exact (by decide : (2 : Fin 3) ≠ 0)
        (L0RedClosingColours.reading_injective data root cubic C 12 (same.trans h12zero.symm))
    · intro same
      exact (by decide : (2 : Fin 3) ≠ 1)
        (L0RedClosingColours.reading_injective data root cubic C 12 (same.trans h12one.symm))
  rintro ⟨v,s⟩
  fin_cases v
  · simpa [colours] using h0 s
  · simpa [colours] using h1 s
  · simpa [colours] using h2 s
  · simpa [colours] using h3 s
  · simpa [colours] using h4 s
  · simpa [colours] using h5 s
  · simpa [colours] using h6 s
  · simpa [colours] using h7 s
  · simpa [colours] using h8 s
  · simpa [colours] using h9 s
  · simpa [colours] using h10 s
  · fin_cases s <;> first | exact h11zero | exact h11one | exact blueEdge
  · fin_cases s <;> first | exact h12zero | exact h12one | exact h12two

end
end Mettapedia.GraphTheory.FourColor.L0BlueClosingGeometry
