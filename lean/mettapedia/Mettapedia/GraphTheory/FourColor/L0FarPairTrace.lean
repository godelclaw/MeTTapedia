import Mettapedia.GraphTheory.FourColor.L0WiredCapTrace
import Mettapedia.GraphTheory.FourColor.PartialCubicDartRoutes
import Mettapedia.GraphTheory.FourColor.PartialCubicDartBoundaryCompletion

/-! # Actual rotations for the far placement in a pentagon pair

The original path leaves the middle corner of one pentagon. Two actual
pentagonal periods supply the two closing reversals. All other known
edges are rotations and reversals of the same directed source edge.
-/
namespace Mettapedia.GraphTheory.FourColor.L0FarPairTrace

open _root_.SimpleGraph SimpleGraphDartRotation PhysicalForkCodeFaces
open PartialCubicDartSeparation
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

abbrev Vertex := Fin 11
abbrev Slot := Vertex × Fin 3

def rotate (d : Slot) : Slot := (d.1,d.2+1)
def flip (d : Slot) : Option Slot :=
  ![![some (7,1),some (4,1),some (1,0)],
    ![some (0,2),some (2,0),none],
    ![some (1,1),some (3,0),none],
    ![some (2,1),some (4,0),none],
    ![some (3,1),some (0,1),some (5,0)],
    ![some (4,2),some (6,0),none],
    ![some (5,1),some (7,0),some (8,1)],
    ![some (6,1),some (0,0),none],
    ![none,some (6,2),some (9,0)],
    ![some (8,2),none,some (10,0)],
    ![some (9,2),none,none]] d.1 d.2

def diagram : Diagram Vertex where
  rotate := rotate
  flip := flip
  flip_reverse := by decide +kernel

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
local instance traceEdgeDecidableEq : DecidableEq G.edgeSet := Subtype.instDecidableEq
variable (data : Data G) (root : G.Dart)

def next (d : G.Dart) : G.Dart := (data.vertexRotation d).symm

def bases (v : Vertex) : G.Dart :=
  if h : v.val<8 then L0WiredCapTrace.bases data root v else
    let R := data.vertexRotation
    let g := L0WiredCapTrace.bases data root 6
    let x := R (R (R (R g)).symm)
    let y := (R (R x)).symm
    let z := (R (R y)).symm
    ![x,y,z] ⟨v.val-8,by omega⟩

def orbit (anchor : G.Dart) (s : Fin 3) : G.Dart :=
  ![anchor,data.vertexRotation anchor,data.vertexRotation (data.vertexRotation anchor)] s

def dart (d : Slot) : G.Dart := orbit data (bases data root d.1) d.2

def vertex (v : Vertex) : V := (bases data root v).fst

private theorem orbit_fst (anchor : G.Dart) (s : Fin 3) :
    (orbit data anchor s).fst=anchor.fst := by
  fin_cases s <;> simp [orbit,data.vertexRotation_fst]

theorem dart_fst (d : Slot) : (dart data root d).fst=vertex data root d.1 :=
  orbit_fst data (bases data root d.1) d.2

/-- The new placement reuses the exact previously checked cap frame. -/
theorem cap_dart (v : Vertex) (s : Fin 3) (h : v.val<8) :
    dart data root (v,s)=L0WiredCapTrace.dart data root (v,s) := by
  have same : bases data root v=L0WiredCapTrace.bases data root v := by
    simp only [bases,h,dif_pos]
  simp only [dart,same,orbit,L0WiredCapTrace.dart]

variable (cubic : Cubic3 data.toRotationSystem)
include cubic

theorem rotation_cube (d : G.Dart) :
    data.vertexRotation (data.vertexRotation (data.vertexRotation d)) = d := cubic.cube d

private theorem orbit_rotate (anchor : G.Dart) (s : Fin 3) :
    orbit data anchor (s+1)=data.vertexRotation (orbit data anchor s) := by
  fin_cases s
  · rfl
  · rfl
  · exact (cubic.cube anchor).symm

theorem dart_rotate (d : Slot) :
    dart data root (rotate d)=data.vertexRotation (dart data root d) :=
  orbit_rotate data cubic (bases data root d.1) d.2

private theorem orbit_slots_injective (anchor : G.Dart) :
    Function.Injective (orbit data anchor) := by
  have first := cubic.moves anchor
  have second := cubic.moves (data.vertexRotation anchor)
  have third : data.vertexRotation (data.vertexRotation anchor) ≠
      anchor := by
    intro same
    have h := congrArg data.vertexRotation same
    rw [rotation_cube data cubic] at h
    exact first h.symm
  intro a b same
  fin_cases a <;> fin_cases b <;> simp only [orbit] at same <;>
    first | rfl | exact (first same).elim | exact (first same.symm).elim |
      exact (second same).elim | exact (second same.symm).elim |
      exact (third same).elim | exact (third same.symm).elim


theorem dart_injective_at (v : Vertex) : Function.Injective (fun s => dart data root (v,s)) :=
  orbit_slots_injective data cubic (bases data root v)

theorem dart_surjective_at (v : Vertex) (d : G.Dart) (atVertex : d.fst = vertex data root v) :
    ∃ s, dart data root (v,s) = d := by
  rcases cubic.fiber (bases data root v) d atVertex with eq | eq | eq
  · exact ⟨0,eq.symm⟩
  · exact ⟨1,eq.symm⟩
  · exact ⟨2,eq.symm⟩

/-- The two non-tree reversals are supplied by the actual pentagonal periods. -/
def Closings : Prop :=
  (dart data root (3,1)).symm = dart data root (4,0) ∧
  (dart data root (7,1)).symm = dart data root (0,0)

theorem pentagonal_closings
    (first : (data.toRotationSystem.phi ^ 5) (data.vertexRotation root) =
      data.vertexRotation root)
    (second : (data.toRotationSystem.phi ^ 5) root = root) :
    (dart data root (3,1)).symm = dart data root (4,0) ∧
      (dart data root (7,1)).symm = dart data root (0,0) := by
  have given := L0WiredCapTrace.pentagonal_closings data root cubic first second
  constructor
  · rw [cap_dart data root 3 1 (by decide),cap_dart data root 4 0 (by decide)]
    exact given.1
  · rw [cap_dart data root 7 1 (by decide),cap_dart data root 0 0 (by decide)]
    exact given.2

theorem dart_flip (closing : Closings data root) (d e : Slot)
    (known : flip d=some e) : (dart data root d).symm=dart data root e := by
  have edge0 : (dart data root (0,0)).symm=dart data root (7,1) := by
    exact (congrArg SimpleGraph.Dart.symm closing.2).symm
  have edge1 : (dart data root (0,1)).symm=dart data root (4,1) := by
    change (data.vertexRotation (data.vertexRotation (data.vertexRotation root))).symm =
      data.vertexRotation (data.vertexRotation (data.vertexRotation root.symm))
    rw [rotation_cube data cubic,rotation_cube data cubic]
  have edge2 : (dart data root (0,2)).symm=dart data root (1,0) := by
    change (data.vertexRotation (data.vertexRotation (data.vertexRotation
      (data.vertexRotation root)))).symm=(data.vertexRotation root).symm
    rw [rotation_cube data cubic]
  have edge3 : (dart data root (1,1)).symm=dart data root (2,0) := by
    rfl
  have edge4 : (dart data root (2,1)).symm=dart data root (3,0) := by
    rfl
  have edge5 : (dart data root (3,1)).symm=dart data root (4,0) := by
    exact closing.1
  have edge6 : (dart data root (4,2)).symm=dart data root (5,0) := by
    change (data.vertexRotation (data.vertexRotation (data.vertexRotation
      (data.vertexRotation root.symm)))).symm=(data.vertexRotation root.symm).symm
    rw [rotation_cube data cubic]
  have edge7 : (dart data root (5,1)).symm=dart data root (6,0) := by
    rfl
  have edge8 : (dart data root (6,1)).symm=dart data root (7,0) := by
    rfl
  have edge9 : (dart data root (6,2)).symm=dart data root (8,1) := by
    change (data.vertexRotation (data.vertexRotation (L0WiredCapTrace.bases data root 6))).symm =
      data.vertexRotation (data.vertexRotation (data.vertexRotation
        (data.vertexRotation (data.vertexRotation (L0WiredCapTrace.bases data root 6))).symm))
    rw [rotation_cube data cubic]
  have edge10 : (dart data root (8,2)).symm=dart data root (9,0) := by
    rfl
  have edge11 : (dart data root (9,2)).symm=dart data root (10,0) := by
    rfl
  rcases d with ⟨v,t⟩
  fin_cases v <;> fin_cases t <;> simp only [flip] at known
  · cases Option.some.inj known
    exact edge0
  · cases Option.some.inj known
    exact edge1
  · cases Option.some.inj known
    exact edge2
  · cases Option.some.inj known
    exact (congrArg SimpleGraph.Dart.symm edge2).symm
  · cases Option.some.inj known
    exact edge3
  · cases known
  · cases Option.some.inj known
    exact (congrArg SimpleGraph.Dart.symm edge3).symm
  · cases Option.some.inj known
    exact edge4
  · cases known
  · cases Option.some.inj known
    exact (congrArg SimpleGraph.Dart.symm edge4).symm
  · cases Option.some.inj known
    exact edge5
  · cases known
  · cases Option.some.inj known
    exact (congrArg SimpleGraph.Dart.symm edge5).symm
  · cases Option.some.inj known
    exact (congrArg SimpleGraph.Dart.symm edge1).symm
  · cases Option.some.inj known
    exact edge6
  · cases Option.some.inj known
    exact (congrArg SimpleGraph.Dart.symm edge6).symm
  · cases Option.some.inj known
    exact edge7
  · cases known
  · cases Option.some.inj known
    exact (congrArg SimpleGraph.Dart.symm edge7).symm
  · cases Option.some.inj known
    exact edge8
  · cases Option.some.inj known
    exact edge9
  · cases Option.some.inj known
    exact (congrArg SimpleGraph.Dart.symm edge8).symm
  · cases Option.some.inj known
    exact (congrArg SimpleGraph.Dart.symm edge0).symm
  · cases known
  · cases known
  · cases Option.some.inj known
    exact (congrArg SimpleGraph.Dart.symm edge9).symm
  · cases Option.some.inj known
    exact edge10
  · cases Option.some.inj known
    exact (congrArg SimpleGraph.Dart.symm edge10).symm
  · cases known
  · cases Option.some.inj known
    exact edge11
  · cases Option.some.inj known
    exact (congrArg SimpleGraph.Dart.symm edge11).symm
  · cases known
  · cases known

def realization (closing : Closings data root) : Realization diagram G where
  vertex := vertex data root
  dart := dart data root
  fst := dart_fst data root
  slots_injective := dart_injective_at data root cubic
  slots_surjective := dart_surjective_at data root cubic
  rotation := data.vertexRotation
  rotate_eq := dart_rotate data root cubic
  flip_eq := dart_flip data root cubic closing

def reading (C : data.toRotationSystem.EdgeColoring Color) (d : Slot) : Color :=
  C (data.toRotationSystem.edgeOf (dart data root d))

def colours (d : Slot) : Color :=
  ![![red,purple,blue],![blue,red,purple],![red,blue,purple],![blue,red,purple],![red,purple,blue],![blue,red,purple],![red,blue,purple],![blue,red,purple],![red,purple,blue],![blue,purple,red],![red,purple,blue]] d.1 d.2

end
end Mettapedia.GraphTheory.FourColor.L0FarPairTrace
