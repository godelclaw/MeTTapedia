import Mettapedia.GraphTheory.FourColor.L0RedClosingTrace

/-! # Same-source colour supply for the red closing hexagon

The marked pair supplies the alternating cap. Proper cubic stars propagate
the canonical path readings through the forced hexagon. No colouring of
the exterior is replaced or selected independently.
-/
namespace Mettapedia.GraphTheory.FourColor.L0RedClosingColours

open Equiv Equiv.Perm _root_.SimpleGraph SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24OrbitFaceTwoSided
open GoertzelV24OrbitFaceCurvatureBulk GoertzelV24FaceDualConnectedness
open GoertzelV24OrbitFaceCyclicOrder NestedKempeRegionExchange
open L0RedClosingTrace
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

def perimeterSlot : Fin 8 → Slot :=
  ![(0,2),(1,1),(2,1),(4,0),(4,2),(5,1),(6,1),(0,0)]

private theorem expected_proper : ∀ v : Vertex,
    (∀ s : Fin 3, colours (v,s) ≠ 0) ∧ Function.Injective (fun s => colours (v,s)) := by
  unfold Function.Injective
  decide +kernel

private theorem third_unique : ∀ a b x y : Color,
    a ≠ 0 → b ≠ 0 → a ≠ b → x ≠ 0 → x ≠ a → x ≠ b →
      y ≠ 0 → y ≠ a → y ≠ b → x = y := by
  intro a b x y ha hb hab hx hxa hxb hy hya hyb
  fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;> simp_all

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  (data : Data G) (root : G.Dart)
  (cubic : PhysicalForkCodeFaces.Cubic3 data.toRotationSystem)
local instance redColoursEdgeDecidableEq : DecidableEq G.edgeSet := Subtype.instDecidableEq
include cubic

theorem reading_injective (C : data.toRotationSystem.EdgeColoring Color) (v : Vertex) :
    Function.Injective (fun s => reading data root C (v,s)) := by
  intro i j equal
  by_contra ne
  have edges : data.toRotationSystem.edgeOf (dart data root (v,i)) ≠
      data.toRotationSystem.edgeOf (dart data root (v,j)) := by
    intro same
    apply ne
    apply dart_injective_at data root cubic v
    apply data.toRotationSystem.edgeOf_injOn_dartsAt (vertex data root v)
      (by simpa [RotationSystem.dartsAt] using dart_fst data root (v,i))
      (by simpa [RotationSystem.dartsAt] using dart_fst data root (v,j)) same
  exact C.valid (data.toRotationSystem.edgeAdjacencyGraph_adj_of_mem_incidentEdges edges
    (data.toRotationSystem.mem_incidentEdges_iff.mpr ⟨dart data root (v,i),rfl,dart_fst data root (v,i)⟩)
    (data.toRotationSystem.mem_incidentEdges_iff.mpr ⟨dart data root (v,j),rfl,dart_fst data root (v,j)⟩)) equal

theorem star_of_two (C : data.toRotationSystem.EdgeColoring Color)
    (tait : data.toRotationSystem.IsTaitEdgeColoring C)
    (v : Vertex) (i j : Fin 3) (different : i ≠ j)
    (first : reading data root C (v,i) = colours (v,i))
    (second : reading data root C (v,j) = colours (v,j)) :
    ∀ s, reading data root C (v,s) = colours (v,s) := by
  intro s
  by_cases si : s = i
  · subst s; exact first
  by_cases sj : s = j
  · subst s; exact second
  apply third_unique (colours (v,i)) (colours (v,j))
    (reading data root C (v,s)) (colours (v,s))
    ((expected_proper v).1 i) ((expected_proper v).1 j)
    ((expected_proper v).2.ne different) (tait _)
  · exact fun same => si (reading_injective data root cubic C v (same.trans first.symm))
  · exact fun same => sj (reading_injective data root cubic C v (same.trans second.symm))
  · exact (expected_proper v).1 s
  · exact (expected_proper v).2.ne si
  · exact (expected_proper v).2.ne sj

omit cubic in
theorem marked_perimeter
    (C : data.toRotationSystem.EdgeColoring Color)
    (component : (C.bicoloredSubgraph red blue).ConnectedComponent)
    (boundary : ∀ d, data.toRotationSystem.edgeOf d ∈ C.kempeComponentSet red blue component ↔
      Separates data.toRotationSystem (L0MarkedPentagonPair.faces data root) d)
    (two : OrbitFacesTwoSided data.toRotationSystem) (connected : G.Connected)
    (sphere : OrbitSphericalCubicMapData data.toRotationSystem)
    (rotation : VertexRotationCyclic data.toRotationSystem)
    (cyclic : CyclicallyFiveEdgeConnected G)
    (first : (data.toRotationSystem.faceOrbit (data.vertexRotation root)).card = 5)
    (second : (data.toRotationSystem.faceOrbit root).card = 5)
    (cubic : PhysicalForkCodeFaces.Cubic3 data.toRotationSystem)
    (pathPort : reading data root C (1,1) = blue) :
    ∀ i, reading data root C (perimeterSlot i) = L0WiredCapSource.alternating i := by
  have h1 : L0MarkedPentagonPair.perimeterField data root C 1 = blue := pathPort
  have active := L0MarkedPentagonPair.perimeter_active data root cubic C component boundary
    two connected sphere rotation cyclic first second 2
  have adjacent := L0MarkedPentagonPair.perimeter_adjacent data root cubic C first second 1
  have h2 : L0MarkedPentagonPair.perimeterField data root C 2 = red := by
    exact active.resolve_right (fun same => adjacent (h1.trans same.symm))
  have pathRed : C (data.toRotationSystem.edgeOf (L0WiredCapTrace.dart data root (3,0))) = red :=
    (congrArg C (data.toRotationSystem.edge_alpha (L0WiredCapTrace.dart data root (2,1)))).trans h2
  have alternating := L0MarkedPentagonPair.alternating_of_marked_pair data root cubic C component
    boundary two connected sphere rotation cyclic first second pathRed
  intro i
  have value := congrFun alternating i
  have same : dart data root (perimeterSlot i) =
      L0WiredCapTrace.dart data root (L0MarkedPentagonPair.perimeterSlot i) := by
    fin_cases i <;> rfl
  exact (congrArg (fun d : G.Dart => C (data.toRotationSystem.edgeOf d)) same).trans value

/-- Properness forces both purple ends of the three-edge arc. The native
five/six alternatives then supply the actual closing edge. -/
theorem supplied_closing
    (C : data.toRotationSystem.EdgeColoring Color)
    (tait : data.toRotationSystem.IsTaitEdgeColoring C)
    (first : (data.toRotationSystem.faceOrbit (data.vertexRotation root)).card = 5)
    (second : (data.toRotationSystem.faceOrbit root).card = 5)
    (small : (data.toRotationSystem.faceOrbit (dart data root (2,0))).card = 5 ∨
      (data.toRotationSystem.faceOrbit (dart data root (2,0))).card = 6)
    (perimeter : ∀ i, reading data root C (perimeterSlot i) = L0WiredCapSource.alternating i)
    (pathBlue : reading data root C (8,2) = blue)
    (pathRed : reading data root C (9,2) = red) :
    Closings data root ∧ (data.toRotationSystem.faceOrbit (dart data root (2,0))).card = 6 := by
  have twoZero : reading data root C (2,0) = blue := by
    have reversed : dart data root (2,0) = (dart data root (1,1)).symm := by rfl
    exact (congrArg (fun d : G.Dart => C (data.toRotationSystem.edgeOf d)) reversed).trans
      ((congrArg C (data.toRotationSystem.edge_alpha _)).trans (perimeter 1))
  have two := star_of_two data root cubic C tait 2 0 1 (by decide) twoZero (perimeter 2)
  have nineZero : reading data root C (9,0) = blue :=
    (congrArg C (data.toRotationSystem.edge_alpha (dart data root (8,2)))).trans pathBlue
  have nine := star_of_two data root cubic C tait 9 0 2 (by decide) nineZero pathRed
  exact closings_of_faces data root cubic C first second small ((nine 1).trans (two 2).symm)

/-- The thirteen local stars are derived from the marked cap, the same
canonical path witness, its last port, and the observed red closing edge. -/
theorem supplied_colours
    (C : data.toRotationSystem.EdgeColoring Color)
    (tait : data.toRotationSystem.IsTaitEdgeColoring C)
    (closing : Closings data root)
    (perimeter : ∀ i, reading data root C (perimeterSlot i) = L0WiredCapSource.alternating i)
    (pathBlue : reading data root C (8,2) = blue)
    (pathRed : reading data root C (9,2) = red)
    (lastPort : reading data root C (10,1) = purple)
    (redEdge : reading data root C (11,2) = red) :
    ∀ d, reading data root C d = colours d := by
  have reverse (d e : Slot) (known : flip d = some e) :
      reading data root C e = reading data root C d := by
    have same := congrArg (fun d : G.Dart => C (data.toRotationSystem.edgeOf d))
      (dart_flip data root cubic closing d e known)
    exact same.symm.trans (congrArg C (data.toRotationSystem.edge_alpha _))
  have h0 := star_of_two data root cubic C tait 0 0 2 (by decide) (perimeter 7) (perimeter 0)
  have h1 := star_of_two data root cubic C tait 1 0 1 (by decide)
    ((reverse (0,2) (1,0) (by decide)).trans (h0 2)) (perimeter 1)
  have h2 := star_of_two data root cubic C tait 2 0 1 (by decide)
    ((reverse (1,1) (2,0) (by decide)).trans (h1 1)) (perimeter 2)
  have h4 := star_of_two data root cubic C tait 4 0 2 (by decide) (perimeter 3) (perimeter 4)
  have h3 := star_of_two data root cubic C tait 3 0 1 (by decide)
    ((reverse (2,1) (3,0) (by decide)).trans (h2 1))
    ((reverse (4,0) (3,1) (by decide)).trans (h4 0))
  have h5 := star_of_two data root cubic C tait 5 0 1 (by decide)
    ((reverse (4,2) (5,0) (by decide)).trans (h4 2)) (perimeter 5)
  have h6 := star_of_two data root cubic C tait 6 0 1 (by decide)
    ((reverse (5,1) (6,0) (by decide)).trans (h5 1)) (perimeter 6)
  have h7 := star_of_two data root cubic C tait 7 0 1 (by decide)
    ((reverse (6,1) (7,0) (by decide)).trans (h6 1))
    ((reverse (0,0) (7,1) (by decide)).trans (h0 0))
  have h8 := star_of_two data root cubic C tait 8 1 2 (by decide)
    ((reverse (1,2) (8,1) (by decide)).trans (h1 2)) pathBlue
  have h9 := star_of_two data root cubic C tait 9 0 2 (by decide)
    ((reverse (8,2) (9,0) (by decide)).trans (h8 2)) pathRed
  have h10 := star_of_two data root cubic C tait 10 0 1 (by decide)
    ((reverse (9,2) (10,0) (by decide)).trans (h9 2)) lastPort
  have h11 := star_of_two data root cubic C tait 11 0 2 (by decide)
    ((reverse (2,2) (11,0) (by decide)).trans (h2 2)) redEdge
  have h12 := star_of_two data root cubic C tait 12 0 1 (by decide)
    ((reverse (9,1) (12,0) (by decide)).trans (h9 1))
    ((reverse (11,2) (12,1) (by decide)).trans (h11 2))
  rintro ⟨v,s⟩
  fin_cases v
  · exact h0 s
  · exact h1 s
  · exact h2 s
  · exact h3 s
  · exact h4 s
  · exact h5 s
  · exact h6 s
  · exact h7 s
  · exact h8 s
  · exact h9 s
  · exact h10 s
  · exact h11 s
  · exact h12 s

end
end Mettapedia.GraphTheory.FourColor.L0RedClosingColours
