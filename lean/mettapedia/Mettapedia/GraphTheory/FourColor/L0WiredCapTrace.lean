import Mettapedia.GraphTheory.FourColor.L0ForcedCapFace
import Mettapedia.GraphTheory.FourColor.PartialCubicDartRoutes

/-! # The face-derived cap trace before vertex separation

Two pentagonal periods and the forced wire determine all retained reversals.
The trace is built from actual rotations and edge reversals before any
injectivity assumption. One residual potential collision is tested using
the same actual colouring as the smaller path.
-/
namespace Mettapedia.GraphTheory.FourColor.L0WiredCapTrace

open SimpleGraph SimpleGraphDartRotation PhysicalForkCodeFaces
open PartialCubicDartSeparation
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false

abbrev Vertex := Fin 11
abbrev Slot := Vertex × Fin 3

def rotate (d : Slot) : Slot := (d.1,d.2+1)
def flip (d : Slot) : Option Slot :=
  ![![some (7,1),some (4,1),some (1,0)],
    ![some (0,2),some (2,0),none],
    ![some (1,1),some (3,0),none],
    ![some (2,1),some (4,0),some (8,1)],
    ![some (3,1),some (0,1),some (5,0)],
    ![some (4,2),some (6,0),some (9,1)],
    ![some (5,1),some (7,0),none],
    ![some (6,1),some (0,0),none],
    ![none,some (3,2),some (9,0)],
    ![some (8,2),some (5,2),some (10,0)],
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

def bases : Vertex → G.Dart :=
  let R := data.vertexRotation
  let a := (R root).symm
  let b := next data a
  let c := next data b
  let f := (R root.symm).symm
  let g := next data f
  let h := next data g
  let x := R (R (R (R c)).symm)
  let y := (R (R x)).symm
  let z := (R (R y)).symm
  ![R (R root),a,b,c,R (R root.symm),f,g,h,x,y,z]

def dart (d : Slot) : G.Dart :=
  ![bases data root d.1,data.vertexRotation (bases data root d.1),
    data.vertexRotation (data.vertexRotation (bases data root d.1))] d.2
def vertex (v : Vertex) : V := (bases data root v).fst

theorem dart_fst (d : Slot) : (dart data root d).fst = vertex data root d.1 := by
  rcases d with ⟨v,s⟩
  fin_cases s <;> simp [dart,vertex,data.vertexRotation_fst]

variable (cubic : Cubic3 data.toRotationSystem)
include cubic

theorem rotation_cube (d : G.Dart) :
    data.vertexRotation (data.vertexRotation (data.vertexRotation d)) = d := cubic.cube d

theorem dart_rotate (d : Slot) :
    dart data root (rotate d) = data.vertexRotation (dart data root d) := by
  rcases d with ⟨v,s⟩
  fin_cases s
  · rfl
  · rfl
  · exact (cubic.cube (bases data root v)).symm

theorem dart_injective_at (v : Vertex) : Function.Injective (fun s => dart data root (v,s)) := by
  have first := cubic.moves (bases data root v)
  have second := cubic.moves (data.vertexRotation (bases data root v))
  have third : data.vertexRotation (data.vertexRotation (bases data root v)) ≠
      bases data root v := by
    intro same
    have h := congrArg data.vertexRotation same
    rw [rotation_cube data cubic] at h
    exact first h.symm
  intro a b same
  fin_cases a <;> fin_cases b <;> simp only [dart] at same <;>
    first | rfl | exact (first same).elim | exact (first same.symm).elim |
      exact (second same).elim | exact (second same.symm).elim |
      exact (third same).elim | exact (third same.symm).elim

theorem dart_surjective_at (v : Vertex) (d : G.Dart) (atVertex : d.fst = vertex data root v) :
    ∃ s, dart data root (v,s) = d := by
  rcases cubic.fiber (bases data root v) d atVertex with eq | eq | eq
  · exact ⟨0,eq.symm⟩
  · exact ⟨1,eq.symm⟩
  · exact ⟨2,eq.symm⟩

/-- The three closing reversals are the only non-tree readings. They
are supplied from facial periods and the equal-continuation wire below. -/
def Closings : Prop :=
  (dart data root (3,1)).symm = dart data root (4,0) ∧
  (dart data root (7,1)).symm = dart data root (0,0) ∧
  (dart data root (9,1)).symm = dart data root (5,2)

theorem pentagonal_closings
    (first : (data.toRotationSystem.phi ^ 5) (data.vertexRotation root) =
      data.vertexRotation root)
    (second : (data.toRotationSystem.phi ^ 5) root = root) :
    (dart data root (3,1)).symm = dart data root (4,0) ∧
      (dart data root (7,1)).symm = dart data root (0,0) := by
  let R := data.vertexRotation
  constructor
  · change R ((R ((R (bases data root 3)).symm)).symm) = R root at first
    have one := congrArg SimpleGraph.Dart.symm (R.injective first)
    have two := congrArg (fun d => R (R d)) one
    simp only [SimpleGraph.Dart.symm_symm] at two
    change data.vertexRotation (data.vertexRotation
      (data.vertexRotation ((R (bases data root 3)).symm))) = _ at two
    rw [rotation_cube data cubic] at two
    exact two
  · change R ((R (bases data root 7)).symm) = root at second
    have two := congrArg (fun d => R (R d)) second
    change data.vertexRotation (data.vertexRotation
      (data.vertexRotation ((R (bases data root 7)).symm))) = _ at two
    rw [rotation_cube data cubic] at two
    exact two

/-- Native five/six facial lengths and the same complete colouring supply
the third wire. Its identification is a conclusion, not a trace premise. -/
theorem closings_of_faces (C : data.toRotationSystem.EdgeColoring Color)
    (first : (data.toRotationSystem.phi ^ 5) (data.vertexRotation root) =
      data.vertexRotation root)
    (second : (data.toRotationSystem.phi ^ 5) root = root)
    (small : (data.toRotationSystem.faceOrbit (dart data root (5,0))).card = 5 ∨
      (data.toRotationSystem.faceOrbit (dart data root (5,0))).card = 6)
    (same : C (data.toRotationSystem.edgeOf (dart data root (9,1))) =
      C (data.toRotationSystem.edgeOf (dart data root (5,2)))) : Closings data root := by
  obtain ⟨a,b⟩ := pentagonal_closings data root cubic first second
  refine ⟨a,b,?_⟩
  have forward := L0ForcedCapFace.four_corner_wiring data.toRotationSystem cubic C
    (dart data root (5,0)) (dart data root (4,0)) (dart data root (3,2))
    (dart data root (8,2)) (dart data root (9,1)) (dart data root (5,2))
    (by rfl)
    (by
      have reversed := congrArg SimpleGraph.Dart.symm a
      simp only [SimpleGraph.Dart.symm_symm] at reversed
      change data.vertexRotation ((dart data root (4,0)).symm) = _
      rw [← reversed]
      rfl)
    (by simp [dart,bases,next,rotation_cube data cubic])
    (by rfl)
    (cubic.cube (bases data root 5)) small same
  exact (congrArg SimpleGraph.Dart.symm forward).trans
    (SimpleGraph.Dart.symm_symm _)

theorem dart_flip (closing : Closings data root) (d e : Slot)
    (known : flip d = some e) : (dart data root d).symm = dart data root e := by
  rcases closing with ⟨a,b,c⟩
  rcases d with ⟨v,s⟩
  fin_cases v <;> fin_cases s <;> simp only [flip] at known
  all_goals first | contradiction | cases Option.some.inj known
  all_goals first | exact a | exact b | exact c |
    exact (congrArg SimpleGraph.Dart.symm a).symm |
    exact (congrArg SimpleGraph.Dart.symm b).symm |
    exact (congrArg SimpleGraph.Dart.symm c).symm |
    simp [dart,bases,next,rotation_cube data cubic]

def realization (closing : Closings data root) : Realization diagram G where
  vertex := vertex data root
  dart := dart data root
  fst := dart_fst data root
  slots_injective := dart_injective_at data root cubic
  slots_surjective := dart_surjective_at data root cubic
  rotation := data.vertexRotation
  rotate_eq := dart_rotate data root cubic
  flip_eq := dart_flip data root cubic closing

theorem colour_injective_at {A : Type*} (C : data.toRotationSystem.EdgeColoring A)
    (v : Vertex) : Function.Injective (fun s =>
      C (data.toRotationSystem.edgeOf (dart data root (v,s)))) := by
  intro i j equal
  by_contra ne
  have edge_ne : data.toRotationSystem.edgeOf (dart data root (v,i)) ≠
      data.toRotationSystem.edgeOf (dart data root (v,j)) := by
    intro same
    apply ne
    apply dart_injective_at data root cubic v
    apply data.toRotationSystem.edgeOf_injOn_dartsAt (vertex data root v)
      (by simpa [RotationSystem.dartsAt] using dart_fst data root (v,i))
      (by simpa [RotationSystem.dartsAt] using dart_fst data root (v,j)) same
  apply C.valid (data.toRotationSystem.edgeAdjacencyGraph_adj_of_mem_incidentEdges
    edge_ne (data.toRotationSystem.mem_incidentEdges_iff.mpr
      ⟨dart data root (v,i),rfl,dart_fst data root (v,i)⟩)
    (data.toRotationSystem.mem_incidentEdges_iff.mpr
      ⟨dart data root (v,j),rfl,dart_fst data root (v,j)⟩)) equal

omit cubic in
private theorem third_colour : ∀ x : Color,
    x ≠ 0 → x ≠ red → x ≠ blue → x = purple := by decide +kernel

/-- Actual red/blue star readings on the cap and smaller path supply the
equal purple continuations used by facial closure. -/
theorem closings_of_coloured_faces (C : data.toRotationSystem.EdgeColoring Color)
    (tait : data.toRotationSystem.IsTaitEdgeColoring C)
    (first : (data.toRotationSystem.phi ^ 5) (data.vertexRotation root) =
      data.vertexRotation root)
    (second : (data.toRotationSystem.phi ^ 5) root = root)
    (small : (data.toRotationSystem.faceOrbit (dart data root (5,0))).card = 5 ∨
      (data.toRotationSystem.faceOrbit (dart data root (5,0))).card = 6)
    (capRed : C (data.toRotationSystem.edgeOf (dart data root (5,0))) = red)
    (capBlue : C (data.toRotationSystem.edgeOf (dart data root (5,1))) = blue)
    (pathBlue : C (data.toRotationSystem.edgeOf (dart data root (9,0))) = blue)
    (pathRed : C (data.toRotationSystem.edgeOf (dart data root (9,2))) = red) :
    Closings data root := by
  have atFive := colour_injective_at data root cubic C 5
  have atNine := colour_injective_at data root cubic C 9
  have purpleFive : C (data.toRotationSystem.edgeOf (dart data root (5,2))) = purple := by
    apply third_colour _ (tait _)
    · intro eq
      exact (by decide : (2 : Fin 3) ≠ 0) (atFive (eq.trans capRed.symm))
    · intro eq
      exact (by decide : (2 : Fin 3) ≠ 1) (atFive (eq.trans capBlue.symm))
  have purpleNine : C (data.toRotationSystem.edgeOf (dart data root (9,1))) = purple := by
    apply third_colour _ (tait _)
    · intro eq
      exact (by decide : (1 : Fin 3) ≠ 2) (atNine (eq.trans pathRed.symm))
    · intro eq
      exact (by decide : (1 : Fin 3) ≠ 0) (atNine (eq.trans pathBlue.symm))
  exact closings_of_faces data root cubic C first second small (purpleNine.trans purpleFive.symm)

end
end Mettapedia.GraphTheory.FourColor.L0WiredCapTrace
