import Mettapedia.GraphTheory.FourColor.L0WiredCapSeparation
import Mettapedia.GraphTheory.FourColor.L0AlternatingPentagonPair
import Mettapedia.GraphTheory.FourColor.GoertzelV24CyclicFiveFaceIntersections
import Mettapedia.GraphTheory.FourColor.GoertzelV24OrbitFaceCyclicOrder
import Mettapedia.GraphTheory.FourColor.NestedKempeRegionExchange

/-! # Colours supplied by an actual marked pair of pentagons

The two original quotient faces and the marked component belong to the
same complete source colouring. Unique shared-edge geometry identifies
their perimeter with actual marked edges. Properness and one original
path-port reading then force the alternating eight-edge cap boundary.
-/
namespace Mettapedia.GraphTheory.FourColor.L0MarkedPentagonPair

open Equiv Equiv.Perm _root_.SimpleGraph SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24OrbitFaceCurvatureBulk GoertzelV24OrbitFaceTwoSided
open GoertzelV24OrbitFaceCyclicOrder NestedKempeRegionExchange
open L0WiredCapTrace
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

def perimeterSlot : Fin 8 → Slot :=
  ![(0,2),(1,1),(2,1),(4,0),(4,2),(5,1),(6,1),(0,0)]

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  (data : Data G) (root : G.Dart)
local instance markedPairEdgeDecidableEq : DecidableEq G.edgeSet := Subtype.instDecidableEq

def faces : Finset (OrbitFace data.toRotationSystem) :=
  {dartOrbitFace data.toRotationSystem root,
    dartOrbitFace data.toRotationSystem (data.vertexRotation root)}

def faceRoot (i : Fin 8) : G.Dart := if i.val < 4 then data.vertexRotation root else root
def faceIndex (i : Fin 8) : Nat := if i.val < 4 then i.val else i.val-3
def sharedIndex (i : Fin 8) : Nat := if i.val < 4 then 4 else 0

private theorem index_bounds : ∀ i : Fin 8,
    faceIndex i < 5 ∧ sharedIndex i < 5 ∧ faceIndex i ≠ sharedIndex i := by
  unfold faceIndex sharedIndex
  decide +kernel

theorem period_five (d : G.Dart) (length : (data.toRotationSystem.faceOrbit d).card = 5) :
    (data.toRotationSystem.phi^5) d = d := by
  simpa only [length] using
    (phi_isCycleOn_faceOrbit data.toRotationSystem d).pow_card_apply
      (data.toRotationSystem.mem_faceOrbit_self d)

theorem reversed_root_face : dartOrbitFace data.toRotationSystem root.symm =
    dartOrbitFace data.toRotationSystem (data.vertexRotation root) := by
  exact (dartOrbitFace_phi_eq data.toRotationSystem root.symm).symm

theorem shared_power
    (first : (data.toRotationSystem.faceOrbit (data.vertexRotation root)).card = 5)
    (i : Fin 8) :
    data.toRotationSystem.edgeOf
      ((data.toRotationSystem.phi^sharedIndex i) (faceRoot data root i)) =
        data.toRotationSystem.edgeOf root := by
  by_cases hi : i.val < 4
  · simp only [faceRoot,sharedIndex,hi,ite_true]
    have pred := L0ForcedCapFace.predecessor_eq_power data.toRotationSystem
      (data.vertexRotation root) 5 (by omega) first
    have back : data.toRotationSystem.phi.symm (data.vertexRotation root) = root.symm := by
      apply data.toRotationSystem.phi.injective
      simp only [Equiv.apply_symm_apply]
      rfl
    rw [show 5-1=4 from rfl,back] at pred
    rw [pred]
    exact data.toRotationSystem.edge_alpha root
  · simp [faceRoot,sharedIndex,hi]

variable (cubic : PhysicalForkCodeFaces.Cubic3 data.toRotationSystem)
include cubic

theorem perimeter_edge_at
    (first : (data.toRotationSystem.faceOrbit (data.vertexRotation root)).card = 5)
    (second : (data.toRotationSystem.faceOrbit root).card = 5)
    (i : Fin 8) :
    data.toRotationSystem.edgeOf (dart data root (perimeterSlot i)) =
      data.toRotationSystem.edgeOf
        ((data.toRotationSystem.phi^faceIndex i) (faceRoot data root i)) := by
  obtain ⟨a,b⟩ := pentagonal_closings data root cubic
    (period_five data _ first) (period_five data _ second)
  fin_cases i
  · simp [perimeterSlot,dart,bases,next,rotation_cube data cubic,faceIndex,faceRoot]
  · rfl
  · rfl
  · change data.toRotationSystem.edgeOf (dart data root (4,0)) =
      data.toRotationSystem.edgeOf (dart data root (3,1))
    exact (congrArg data.toRotationSystem.edgeOf a).symm.trans
      (data.toRotationSystem.edge_alpha _)
  · simp [perimeterSlot,dart,bases,next,rotation_cube data cubic,faceIndex,faceRoot]
  · rfl
  · rfl
  · change data.toRotationSystem.edgeOf (dart data root (0,0)) =
      data.toRotationSystem.edgeOf (dart data root (7,1))
    exact (congrArg data.toRotationSystem.edgeOf b).symm.trans
      (data.toRotationSystem.edge_alpha _)

omit cubic in
theorem perimeter_not_shared
    (two : OrbitFacesTwoSided data.toRotationSystem)
    (first : (data.toRotationSystem.faceOrbit (data.vertexRotation root)).card = 5)
    (second : (data.toRotationSystem.faceOrbit root).card = 5)
    (i : Fin 8) :
    data.toRotationSystem.edgeOf
      ((data.toRotationSystem.phi^faceIndex i) (faceRoot data root i)) ≠
        data.toRotationSystem.edgeOf root := by
  let RS := data.toRotationSystem
  let r := faceRoot data root i
  have length : (RS.faceOrbit r).card = 5 := by
    dsimp [r,faceRoot]
    split <;> assumption
  let a : Fin (RS.faceOrbit r).card := ⟨faceIndex i,by rw [length];exact (index_bounds i).1⟩
  let b : Fin (RS.faceOrbit r).card := ⟨sharedIndex i,by rw [length];exact (index_bounds i).2.1⟩
  have faceA : dartOrbitFace RS ((RS.phi^faceIndex i) r) = dartOrbitFace RS r := by
    exact (mem_orbitFaceDarts_iff RS _ _).mp (by
      rw [orbitFaceDarts_dartOrbitFace_eq_faceOrbit]
      exact faceOrbitDartAt_mem RS r a)
  have faceB : dartOrbitFace RS ((RS.phi^sharedIndex i) r) = dartOrbitFace RS r := by
    exact (mem_orbitFaceDarts_iff RS _ _).mp (by
      rw [orbitFaceDarts_dartOrbitFace_eq_faceOrbit]
      exact faceOrbitDartAt_mem RS r b)
  intro same
  have equalEdges : RS.edgeOf ((RS.phi^faceIndex i) r) =
      RS.edgeOf ((RS.phi^sharedIndex i) r) := same.trans (shared_power data root first i).symm
  rcases RS.edge_fiber_two_cases rfl equalEdges.symm with equal | reverse
  · have equality : faceOrbitDartAt RS r a = faceOrbitDartAt RS r b := equal.symm
    have pos := faceOrbitDartAt_injective RS r equality
    exact (index_bounds i).2.2 (congrArg Fin.val pos)
  · apply two ((RS.phi^faceIndex i) r)
    rw [← reverse,faceA,faceB]

omit cubic in
theorem pair_faces_distinct (two : OrbitFacesTwoSided data.toRotationSystem) :
    dartOrbitFace data.toRotationSystem root ≠
      dartOrbitFace data.toRotationSystem (data.vertexRotation root) := by
  rw [← reversed_root_face]
  exact two root

omit cubic in
/-- A non-shared edge incident with either selected face leaves the pair.
The other incident face cannot secretly be the second selected face. -/
theorem nonshared_separates
    (two : OrbitFacesTwoSided data.toRotationSystem) (connected : G.Connected)
    (sphere : OrbitSphericalCubicMapData data.toRotationSystem)
    (rotation : VertexRotationCyclic data.toRotationSystem)
    (cyclic : CyclicallyFiveEdgeConnected G)
    (d : G.Dart) (inside : dartOrbitFace data.toRotationSystem d ∈ faces data root)
    (different : data.toRotationSystem.edgeOf d ≠ data.toRotationSystem.edgeOf root) :
    Separates data.toRotationSystem (faces data root) d := by
  classical
  let RS := data.toRotationSystem
  have rootLeft := edgeOf_mem_orbitFaceBoundary_dartOrbitFace RS root
  have rootRight : RS.edgeOf root ∈ orbitFaceBoundary RS (dartOrbitFace RS (data.vertexRotation root)) := by
    rw [← reversed_root_face,← RS.edge_alpha root]
    exact edgeOf_mem_orbitFaceBoundary_dartOrbitFace RS root.symm
  have outside : dartOrbitFace RS (RS.alpha d) ∉ faces data root := by
    intro other
    have dLeft := edgeOf_mem_orbitFaceBoundary_dartOrbitFace RS d
    have dRight : RS.edgeOf d ∈ orbitFaceBoundary RS (dartOrbitFace RS (RS.alpha d)) := by
      rw [← RS.edge_alpha d]
      exact edgeOf_mem_orbitFaceBoundary_dartOrbitFace RS (RS.alpha d)
    have ins : dartOrbitFace RS d = dartOrbitFace RS root ∨
        dartOrbitFace RS d = dartOrbitFace RS (data.vertexRotation root) := by simpa [faces] using inside
    have out : dartOrbitFace RS (RS.alpha d) = dartOrbitFace RS root ∨
        dartOrbitFace RS (RS.alpha d) = dartOrbitFace RS (data.vertexRotation root) := by simpa [faces] using other
    rcases ins with l | r <;> rcases out with l' | r'
    · exact two d (l.trans l'.symm)
    · rw [l] at dLeft
      rw [r'] at dRight
      exact different (GoertzelV24CyclicFiveFaceIntersections.edge_eq_of_mem_distinct_orbitFace_pair_of_vertexRotation
        data two connected sphere rotation cyclic (pair_faces_distinct data root two)
        dLeft dRight rootLeft rootRight)
    · rw [r] at dLeft
      rw [l'] at dRight
      exact different (GoertzelV24CyclicFiveFaceIntersections.edge_eq_of_mem_distinct_orbitFace_pair_of_vertexRotation
        data two connected sphere rotation cyclic (pair_faces_distinct data root two)
        dRight dLeft rootLeft rootRight)
    · exact two d (r.trans r'.symm)
  exact .inl ⟨inside,outside⟩

include cubic in
/-- Every perimeter edge is in the actual marked component of the same
complete source field. No perimeter colours are an input. -/
theorem perimeter_active (C : data.toRotationSystem.EdgeColoring Color)
    (component : (C.bicoloredSubgraph red blue).ConnectedComponent)
    (boundary : ∀ d, data.toRotationSystem.edgeOf d ∈
      C.kempeComponentSet red blue component ↔ Separates data.toRotationSystem (faces data root) d)
    (two : OrbitFacesTwoSided data.toRotationSystem) (connected : G.Connected)
    (sphere : OrbitSphericalCubicMapData data.toRotationSystem)
    (rotation : VertexRotationCyclic data.toRotationSystem)
    (cyclic : CyclicallyFiveEdgeConnected G)
    (first : (data.toRotationSystem.faceOrbit (data.vertexRotation root)).card = 5)
    (second : (data.toRotationSystem.faceOrbit root).card = 5) (i : Fin 8) :
    C (data.toRotationSystem.edgeOf (dart data root (perimeterSlot i))) = red ∨
      C (data.toRotationSystem.edgeOf (dart data root (perimeterSlot i))) = blue := by
  rw [perimeter_edge_at data root cubic first second i]
  let d := (data.toRotationSystem.phi^faceIndex i) (faceRoot data root i)
  have inFace : dartOrbitFace data.toRotationSystem d =
      dartOrbitFace data.toRotationSystem (faceRoot data root i) := by
    exact Quotient.sound ((Equiv.Perm.sameCycle_pow_right).mpr (.refl _ _)).symm
  have inside : dartOrbitFace data.toRotationSystem d ∈ faces data root := by
    rw [inFace]
    by_cases hi : i.val < 4 <;> simp [faceRoot,faces,hi]
  exact C.mem_bicoloredSet_of_mem_kempeComponentSet ((boundary d).mpr
    (nonshared_separates data root two connected sphere rotation cyclic d inside
      (perimeter_not_shared data root two first second i)))

def perimeterField (C : data.toRotationSystem.EdgeColoring Color) (i : Fin 8) : Color :=
  C (data.toRotationSystem.edgeOf (dart data root (perimeterSlot i)))

include cubic in
theorem perimeter_adjacent (C : data.toRotationSystem.EdgeColoring Color)
    (first : (data.toRotationSystem.faceOrbit (data.vertexRotation root)).card = 5)
    (second : (data.toRotationSystem.faceOrbit root).card = 5) (i : Fin 8) :
    perimeterField data root C i ≠ perimeterField data root C (i+1) := by
  have read (j : Fin 8) : perimeterField data root C j =
      C (data.toRotationSystem.edgeOf
        ((data.toRotationSystem.phi^faceIndex j) (faceRoot data root j))) :=
    congrArg C (perimeter_edge_at data root cubic first second j)
  fin_cases i
  · intro same
    apply L0ForcedCapFace.consecutive_colours_ne _ cubic C (data.vertexRotation root)
    exact (read 0).symm.trans (same.trans (read 1))
  · intro same
    apply L0ForcedCapFace.consecutive_colours_ne _ cubic C
      (data.toRotationSystem.phi (data.vertexRotation root))
    exact (read 1).symm.trans (same.trans (read 2))
  · intro same
    apply L0ForcedCapFace.consecutive_colours_ne _ cubic C
      ((data.toRotationSystem.phi^2) (data.vertexRotation root))
    exact (read 2).symm.trans (same.trans (read 3))
  · exact (colour_injective_at data root cubic C 4).ne (by decide : (0 : Fin 3) ≠ 2)
  · intro same
    apply L0ForcedCapFace.consecutive_colours_ne _ cubic C (data.toRotationSystem.phi root)
    exact (read 4).symm.trans (same.trans (read 5))
  · intro same
    apply L0ForcedCapFace.consecutive_colours_ne _ cubic C ((data.toRotationSystem.phi^2) root)
    exact (read 5).symm.trans (same.trans (read 6))
  · intro same
    apply L0ForcedCapFace.consecutive_colours_ne _ cubic C ((data.toRotationSystem.phi^3) root)
    exact (read 6).symm.trans (same.trans (read 7))
  · exact (colour_injective_at data root cubic C 0).ne (by decide : (0 : Fin 3) ≠ 2)

omit cubic in
private theorem opposite : ∀ a b : Color,
    (a = red ∨ a = blue) → (b = red ∨ b = blue) → a ≠ b → b = Equiv.swap red blue a := by
  decide +kernel

include cubic in
/-- The marked side and the original path-port colour force the entire
alternating boundary. This is supply, not an alternating-field premise. -/
theorem alternating_of_marked_pair (C : data.toRotationSystem.EdgeColoring Color)
    (component : (C.bicoloredSubgraph red blue).ConnectedComponent)
    (boundary : ∀ d, data.toRotationSystem.edgeOf d ∈
      C.kempeComponentSet red blue component ↔ Separates data.toRotationSystem (faces data root) d)
    (two : OrbitFacesTwoSided data.toRotationSystem) (connected : G.Connected)
    (sphere : OrbitSphericalCubicMapData data.toRotationSystem)
    (rotation : VertexRotationCyclic data.toRotationSystem)
    (cyclic : CyclicallyFiveEdgeConnected G)
    (first : (data.toRotationSystem.faceOrbit (data.vertexRotation root)).card = 5)
    (second : (data.toRotationSystem.faceOrbit root).card = 5)
    (pathPort : C (data.toRotationSystem.edgeOf (dart data root (3,0))) = red) :
    perimeterField data root C = L0WiredCapSource.alternating := by
  let w := perimeterField data root C
  have active (i) : w i = red ∨ w i = blue :=
    perimeter_active data root cubic C component boundary two connected sphere rotation cyclic first second i
  have step (i : Fin 8) : w (i+1) = Equiv.swap red blue (w i) :=
    opposite _ _ (active i) (active (i+1)) (perimeter_adjacent data root cubic C first second i)
  have h2 : w 2 = red := by
    have rev := data.toRotationSystem.edge_alpha (dart data root (2,1))
    change data.toRotationSystem.edgeOf (dart data root (3,0)) =
      data.toRotationSystem.edgeOf (dart data root (2,1)) at rev
    change C (data.toRotationSystem.edgeOf (dart data root (2,1))) = red
    rwa [← rev]
  have h3 : w 3 = blue := by simpa only [Fin.reduceAdd,h2,Equiv.swap_apply_left] using step 2
  have h4 : w 4 = red := by simpa only [Fin.reduceAdd,h3,Equiv.swap_apply_right] using step 3
  have h5 : w 5 = blue := by simpa only [Fin.reduceAdd,h4,Equiv.swap_apply_left] using step 4
  have h6 : w 6 = red := by simpa only [Fin.reduceAdd,h5,Equiv.swap_apply_right] using step 5
  have h7 : w 7 = blue := by simpa only [Fin.reduceAdd,h6,Equiv.swap_apply_left] using step 6
  have h0 : w 0 = red := by simpa only [Fin.reduceAdd,h7,Equiv.swap_apply_right] using step 7
  have h1 : w 1 = blue := by simpa only [Fin.reduceAdd,h0,Equiv.swap_apply_left] using step 0
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7

include cubic in
/-- The canonical old-path readings and actual marked pair supply all
colour observations consumed by geometric cap recognition. -/
theorem face_readings_of_marked_pair (C : data.toRotationSystem.EdgeColoring Color)
    (component : (C.bicoloredSubgraph red blue).ConnectedComponent)
    (boundary : ∀ d, data.toRotationSystem.edgeOf d ∈
      C.kempeComponentSet red blue component ↔ Separates data.toRotationSystem (faces data root) d)
    (two : OrbitFacesTwoSided data.toRotationSystem) (connected : G.Connected)
    (sphere : OrbitSphericalCubicMapData data.toRotationSystem)
    (rotation : VertexRotationCyclic data.toRotationSystem)
    (cyclic : CyclicallyFiveEdgeConnected G)
    (first : (data.toRotationSystem.faceOrbit (data.vertexRotation root)).card = 5)
    (second : (data.toRotationSystem.faceOrbit root).card = 5)
    (small : (data.toRotationSystem.faceOrbit (dart data root (5,0))).card = 5 ∨
      (data.toRotationSystem.faceOrbit (dart data root (5,0))).card = 6)
    (pathPort : C (data.toRotationSystem.edgeOf (dart data root (3,0))) = red)
    (pathBlue : C (data.toRotationSystem.edgeOf (dart data root (9,0))) = blue)
    (pathRed : C (data.toRotationSystem.edgeOf (dart data root (9,2))) = red) :
    FaceReadings data root C ∧ perimeterField data root C = L0WiredCapSource.alternating := by
  have alternating := alternating_of_marked_pair data root cubic C component boundary two connected
    sphere rotation cyclic first second pathPort
  refine ⟨⟨period_five data _ first,period_five data _ second,small,?_,?_,pathBlue,pathRed,?_⟩,alternating⟩
  · have value := congrFun alternating 4
    change C (data.toRotationSystem.edgeOf (dart data root (4,2))) = red at value
    have reversed : dart data root (5,0) = (dart data root (4,2)).symm := by
      simp [dart,bases,next,rotation_cube data cubic]
    rw [reversed]
    exact (congrArg C (data.toRotationSystem.edge_alpha _)).trans value
  · exact congrFun alternating 5
  · have reversed : (dart data root (1,0)).symm = dart data root (0,2) := by
      simp [dart,bases,next,rotation_cube data cubic]
    have eq := congrArg data.toRotationSystem.edgeOf reversed
    have value := congrFun alternating 0
    change C (data.toRotationSystem.edgeOf (dart data root (0,2))) = red at value
    rw [← eq] at value
    change C (data.toRotationSystem.edgeOf (data.toRotationSystem.alpha (dart data root (1,0)))) = red at value
    rwa [data.toRotationSystem.edge_alpha] at value

end
end Mettapedia.GraphTheory.FourColor.L0MarkedPentagonPair
