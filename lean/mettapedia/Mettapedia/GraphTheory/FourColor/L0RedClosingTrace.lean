import Mettapedia.GraphTheory.FourColor.L0MarkedPentagonPair
import Mettapedia.GraphTheory.FourColor.PartialCubicDartBoundaryCompletion

/-! # The red closing hexagon at the first cap position

The original path leaves the first non-shared corner of two pentagons.
Its three-edge facial arc forces a hexagon. All darts below are obtained
from the same source rotation and reversal; the closing edge is derived
from the facial period. The red case retains a four-edge second exchange.
-/
namespace Mettapedia.GraphTheory.FourColor.L0RedClosingTrace

open Equiv Equiv.Perm _root_.SimpleGraph SimpleGraphDartRotation
open PartialCubicDartSeparation PhysicalForkCodeFaces
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

abbrev Vertex := Fin 13
abbrev Slot := Vertex × Fin 3
def rotate (d : Slot) : Slot := (d.1,d.2+1)
def flip (d : Slot) : Option Slot :=
  ![![some (7,1),some (4,1),some (1,0)],
    ![some (0,2),some (2,0),some (8,1)],
    ![some (1,1),some (3,0),some (11,0)],
    ![some (2,1),some (4,0),none],
    ![some (3,1),some (0,1),some (5,0)],
    ![some (4,2),some (6,0),none],
    ![some (5,1),some (7,0),none],
    ![some (6,1),some (0,0),none],
    ![none,some (1,2),some (9,0)],
    ![some (8,2),some (12,0),some (10,0)],
    ![some (9,2),none,none],
    ![some (2,2),none,some (12,1)],
    ![some (9,1),some (11,2),none]] d.1 d.2

def diagram : Diagram Vertex where
  rotate := rotate
  flip := flip
  flip_reverse := by decide +kernel

def colours (d : Slot) : Color :=
  ![![blue,purple,red],![red,blue,purple],![blue,red,purple],
    ![red,blue,purple],![blue,purple,red],![red,blue,purple],
    ![blue,red,purple],![red,blue,purple],![red,purple,blue],
    ![blue,purple,red],![red,purple,blue],![purple,blue,red],
    ![purple,red,blue]] d.1 d.2

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  (data : Data G) (root : G.Dart)
local instance redTraceEdgeDecidableEq : DecidableEq G.edgeSet := Subtype.instDecidableEq

def bases : Vertex → G.Dart :=
  let old := L0WiredCapTrace.bases data root
  let R := data.vertexRotation
  let x := R (R ((R (R (old 1))).symm))
  let y := (R (R x)).symm
  let z := (R (R y)).symm
  ![old 0,old 1,old 2,old 3,old 4,old 5,old 6,old 7,
    x,y,z,(R (R (old 2))).symm,(R y).symm]

def dart (d : Slot) : G.Dart :=
  ![bases data root d.1,data.vertexRotation (bases data root d.1),
    data.vertexRotation (data.vertexRotation (bases data root d.1))] d.2
def vertex (v : Vertex) : V := (bases data root v).fst
def reading (C : data.toRotationSystem.EdgeColoring Color) (d : Slot) : Color :=
  C (data.toRotationSystem.edgeOf (dart data root d))

theorem dart_fst (d : Slot) : (dart data root d).fst = vertex data root d.1 := by
  rcases d with ⟨v,s⟩
  fin_cases s <;> simp [dart,vertex,data.vertexRotation_fst]

variable (cubic : Cubic3 data.toRotationSystem)
include cubic

theorem cube (d : G.Dart) :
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
  have third : data.vertexRotation (data.vertexRotation (bases data root v)) ≠ bases data root v := by
    intro same
    have h := congrArg data.vertexRotation same
    rw [cube data cubic] at h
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

def Closings : Prop :=
  (dart data root (3,1)).symm = dart data root (4,0) ∧
  (dart data root (7,1)).symm = dart data root (0,0) ∧
  (dart data root (11,2)).symm = dart data root (12,1)

theorem cap_dart (d : Fin 8 × Fin 3) :
    dart data root (d.1.castLE (by decide),d.2) =
      L0WiredCapTrace.dart data root (d.1.castLE (by decide),d.2) := by
  rcases d with ⟨v,s⟩
  fin_cases v <;> fin_cases s <;> rfl

/-- Three known edges and the two purple continuations supply the actual
hexagon and its opposite edge. No distinctness of the new vertices is assumed. -/
theorem closings_of_faces (C : data.toRotationSystem.EdgeColoring Color)
    (first : (data.toRotationSystem.faceOrbit (data.vertexRotation root)).card = 5)
    (second : (data.toRotationSystem.faceOrbit root).card = 5)
    (small : (data.toRotationSystem.faceOrbit (dart data root (2,0))).card = 5 ∨
      (data.toRotationSystem.faceOrbit (dart data root (2,0))).card = 6)
    (same : reading data root C (9,1) = reading data root C (2,2)) :
    Closings data root ∧ (data.toRotationSystem.faceOrbit (dart data root (2,0))).card = 6 := by
  obtain ⟨a,b⟩ := L0WiredCapTrace.pentagonal_closings data root cubic
    (L0MarkedPentagonPair.period_five data _ first)
    (L0MarkedPentagonPair.period_five data _ second)
  have pow3 : (data.toRotationSystem.phi^3) (dart data root (2,0)) = dart data root (9,1) := by
    change data.toRotationSystem.phi (data.toRotationSystem.phi
      (data.toRotationSystem.phi (dart data root (2,0)))) = _
    simp [dart,bases,L0WiredCapTrace.bases,L0WiredCapTrace.next,
      RotationSystem.phi_apply,cube data cubic]
  have prev : data.toRotationSystem.phi.symm (dart data root (2,0)) = dart data root (11,0) := by
    apply data.toRotationSystem.phi.injective
    simp [dart,bases,L0WiredCapTrace.bases,L0WiredCapTrace.next,
      RotationSystem.phi_apply,cube data cubic]
  have reverse : reading data root C (11,0) = reading data root C (2,2) := by
    exact congrArg C (data.toRotationSystem.edge_alpha (dart data root (2,2)))
  have hexagon := (L0ForcedCapFace.three_edge_arc_forces_hexagon
    data.toRotationSystem cubic C (dart data root (2,0)) small (by
      rw [pow3,prev]
      exact same.trans reverse.symm)).1
  have fifth := L0ForcedCapFace.predecessor_eq_power data.toRotationSystem
    (dart data root (2,0)) 6 (by omega) hexagon
  have after : (data.toRotationSystem.phi^5) (dart data root (2,0)) =
      data.vertexRotation ((dart data root (12,1)).symm) := by
    change data.toRotationSystem.phi (data.toRotationSystem.phi (data.toRotationSystem.phi
      (data.toRotationSystem.phi (data.toRotationSystem.phi (dart data root (2,0)))))) = _
    simp [dart,bases,L0WiredCapTrace.bases,L0WiredCapTrace.next,
      RotationSystem.phi_apply,cube data cubic]
  have equal : (dart data root (12,1)).symm = dart data root (11,2) := by
    apply data.vertexRotation.injective
    calc
      _ = (data.toRotationSystem.phi^5) (dart data root (2,0)) := after.symm
      _ = dart data root (11,0) := fifth.trans prev
      _ = _ := dart_rotate data root cubic (11,2)
  refine ⟨⟨?_,?_,?_⟩,hexagon⟩
  · exact a
  · exact b
  · exact (congrArg SimpleGraph.Dart.symm equal).symm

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
    simp [dart,bases,L0WiredCapTrace.bases,L0WiredCapTrace.next,cube data cubic]

def realization (closing : Closings data root) : Realization diagram G where
  vertex := vertex data root
  dart := dart data root
  fst := dart_fst data root
  slots_injective := dart_injective_at data root cubic
  slots_surjective := dart_surjective_at data root cubic
  rotation := data.vertexRotation
  rotate_eq := dart_rotate data root cubic
  flip_eq := dart_flip data root cubic closing

end
end Mettapedia.GraphTheory.FourColor.L0RedClosingTrace
