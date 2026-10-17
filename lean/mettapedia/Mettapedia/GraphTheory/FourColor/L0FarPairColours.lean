import Mettapedia.GraphTheory.FourColor.L0FarPairTrace
import Mettapedia.GraphTheory.FourColor.L0MarkedPentagonPair

/-! # Initial colour supply for the far placement

The same marked component and two actual pentagons force the alternating
cap. The original path readings propagate through its eleven cubic stars.
No repaired colouring or later matching is an input.
-/
namespace Mettapedia.GraphTheory.FourColor.L0FarPairColours

open Equiv Equiv.Perm _root_.SimpleGraph SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24OrbitFaceTwoSided
open GoertzelV24OrbitFaceCurvatureBulk GoertzelV24FaceDualConnectedness
open GoertzelV24OrbitFaceCyclicOrder NestedKempeRegionExchange
open L0FarPairTrace
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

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
  rcases eq_red_or_eq_blue_or_eq_purple_of_ne_zero a ha with rfl|rfl|rfl <;>
    rcases eq_red_or_eq_blue_or_eq_purple_of_ne_zero b hb with rfl|rfl|rfl <;>
    rcases eq_red_or_eq_blue_or_eq_purple_of_ne_zero x hx with rfl|rfl|rfl <;>
    rcases eq_red_or_eq_blue_or_eq_purple_of_ne_zero y hy with rfl|rfl|rfl <;> simp_all

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  (data : Data G) (root : G.Dart)
  (cubic : PhysicalForkCodeFaces.Cubic3 data.toRotationSystem)
local instance farColoursEdgeDecidableEq : DecidableEq G.edgeSet := Subtype.instDecidableEq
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
private theorem opposite : ∀ a b : Color,
    (a=red ∨ a=blue) → (b=red ∨ b=blue) → a≠b →
      b=Color.swap red blue a := by
  intro a b ha hb ne
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> simp_all

omit cubic in
private theorem alternating_six (w : Fin 8 → Color)
    (step : ∀ i : Fin 8, w (i+1)=Color.swap red blue (w i))
    (six : w 6=blue) : ∀ i, w i=colours (perimeterSlot i) := by
  have h6 : w 6=blue := six
  have h7 : w 7=red := by
    simpa only [Fin.reduceAdd,h6,Color.swap_eq_left,Color.swap_eq_right] using step 6
  have h0 : w 0=blue := by
    simpa only [Fin.reduceAdd,h7,Color.swap_eq_left,Color.swap_eq_right] using step 7
  have h1 : w 1=red := by
    simpa only [Fin.reduceAdd,h0,Color.swap_eq_left,Color.swap_eq_right] using step 0
  have h2 : w 2=blue := by
    simpa only [Fin.reduceAdd,h1,Color.swap_eq_left,Color.swap_eq_right] using step 1
  have h3 : w 3=red := by
    simpa only [Fin.reduceAdd,h2,Color.swap_eq_left,Color.swap_eq_right] using step 2
  have h4 : w 4=blue := by
    simpa only [Fin.reduceAdd,h3,Color.swap_eq_left,Color.swap_eq_right] using step 3
  have h5 : w 5=red := by
    simpa only [Fin.reduceAdd,h4,Color.swap_eq_left,Color.swap_eq_right] using step 4
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7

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
    (pathPort : reading data root C (6,1)=blue) :
    ∀ i, reading data root C (perimeterSlot i)=colours (perimeterSlot i) := by
  let w := L0MarkedPentagonPair.perimeterField data root C
  have reads (i : Fin 8) : w i=reading data root C (perimeterSlot i) := by
    apply congrArg (fun d : G.Dart => C (data.toRotationSystem.edgeOf d))
    fin_cases i
    · exact (cap_dart data root 0 2 (by decide)).symm
    · exact (cap_dart data root 1 1 (by decide)).symm
    · exact (cap_dart data root 2 1 (by decide)).symm
    · exact (cap_dart data root 4 0 (by decide)).symm
    · exact (cap_dart data root 4 2 (by decide)).symm
    · exact (cap_dart data root 5 1 (by decide)).symm
    · exact (cap_dart data root 6 1 (by decide)).symm
    · exact (cap_dart data root 0 0 (by decide)).symm
  have active (i) : w i=red ∨ w i=blue :=
    L0MarkedPentagonPair.perimeter_active data root cubic C component boundary
      two connected sphere rotation cyclic first second i
  have step (i : Fin 8) : w (i+1)=Color.swap red blue (w i) :=
    opposite _ _ (active i) (active (i+1))
      (L0MarkedPentagonPair.perimeter_adjacent data root cubic C first second i)
  have result := alternating_six w step ((reads 6).trans pathPort)
  intro i
  exact (reads i).symm.trans (result i)

include cubic in
theorem supplied_colours (C : data.toRotationSystem.EdgeColoring Color)
    (tait : data.toRotationSystem.IsTaitEdgeColoring C) (closing : Closings data root)
    (perimeter : ∀ i, reading data root C (perimeterSlot i)=colours (perimeterSlot i))
    (pathBlue : reading data root C (8,2)=blue)
    (pathRed : reading data root C (9,2)=red)
    (lastPort : reading data root C (10,1)=purple) :
    ∀ d, reading data root C d=colours d := by
  have reverse (d e : Slot) (known : flip d=some e) :
      reading data root C e=reading data root C d := by
    have same := congrArg (fun d : G.Dart => C (data.toRotationSystem.edgeOf d))
      (dart_flip data root cubic closing d e known)
    exact same.symm.trans (congrArg C (data.toRotationSystem.edge_alpha _))
  have h0 := star_of_two data root cubic C tait 0 0 2 (by decide)
    (perimeter 7) (perimeter 0)
  have h1 := star_of_two data root cubic C tait 1 0 1 (by decide)
    ((reverse (0,2) (1,0) (by decide)).trans (h0 2)) (perimeter 1)
  have h2 := star_of_two data root cubic C tait 2 0 1 (by decide)
    ((reverse (1,1) (2,0) (by decide)).trans (h1 1)) (perimeter 2)
  have h4 := star_of_two data root cubic C tait 4 0 2 (by decide)
    (perimeter 3) (perimeter 4)
  have h3 := star_of_two data root cubic C tait 3 0 1 (by decide)
    ((reverse (2,1) (3,0) (by decide)).trans (h2 1)) ((reverse (4,0) (3,1) (by decide)).trans (h4 0))
  have h5 := star_of_two data root cubic C tait 5 0 1 (by decide)
    ((reverse (4,2) (5,0) (by decide)).trans (h4 2)) (perimeter 5)
  have h6 := star_of_two data root cubic C tait 6 0 1 (by decide)
    ((reverse (5,1) (6,0) (by decide)).trans (h5 1)) (perimeter 6)
  have h7 := star_of_two data root cubic C tait 7 0 1 (by decide)
    ((reverse (6,1) (7,0) (by decide)).trans (h6 1)) ((reverse (0,0) (7,1) (by decide)).trans (h0 0))
  have h8 := star_of_two data root cubic C tait 8 1 2 (by decide)
    ((reverse (6,2) (8,1) (by decide)).trans (h6 2)) pathBlue
  have h9 := star_of_two data root cubic C tait 9 0 2 (by decide)
    ((reverse (8,2) (9,0) (by decide)).trans (h8 2)) pathRed
  have h10 := star_of_two data root cubic C tait 10 0 1 (by decide)
    ((reverse (9,2) (10,0) (by decide)).trans (h9 2)) lastPort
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

end
end Mettapedia.GraphTheory.FourColor.L0FarPairColours
