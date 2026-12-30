import MettapediaFourColor.LocalPortSpinLift

/-!
# The two links between the singly occurring colours in each picture
-/
namespace FourColor.Augment.Local.Port.Vertex.Spin
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
open Cube Loom

variable {n : ℕ} {H : SimpleGraph (Point n)}

def linked (H : SimpleGraph (Point n)) (t : Fin 4) (x y : Base) :=
  (Vertex.chains H (before t) (face t x + face t y)).Reachable (foot x) (foot y)

theorem linked.symm {i : Fin 4} {x y : Base} (l : linked H i x y) : linked H i y x := by
  unfold linked
  rw [add_comm]
  exact Reachable.symm l

set_option maxRecDepth 8192 in
theorem line03 (h : Bounds H) : linked H 0 2 4 := by
  let s := face 0 2 + face 0 4
  have a := ((h.on_base 0).trail (show Trail core (face 0) s 2
    [9,20,35,50,51,52,67,82] (baseEnd 6) by unfold s; decide +kernel))
  have b := ((h.on_base 0).trail (show Trail core (face 0) s 4
    [13,26,41,42,28,44,59,60,46,61,76] (baseEnd 0) by unfold s; decide +kernel))
  exact a.trans ((via h 0 6 0 (s := s) (by unfold s post; decide +kernel)).trans b.symm)

set_option maxRecDepth 8192 in
theorem line04 (h : Bounds H) : linked H 0 2 5 := by
  let s := face 0 2 + face 0 5
  exact ((h.on_base 0).trail (show Trail core (face 0) s 2
    [7,18,32,46,75,59,58,57,56,41,27,13,5] 5 by unfold s; decide +kernel))

set_option maxRecDepth 8192 in
theorem line13 (h : Bounds H) : linked H 1 5 2 := by
  let s := face 1 5 + face 1 2
  exact ((h.on_base 1).trail (show Trail core (face 1) s 5
    [13,27,41,56,57,58,59,75,46,32,18,7,2] 2 by unfold s; decide +kernel))

set_option maxRecDepth 8192 in
theorem line14 (h : Bounds H) : linked H 1 5 3 := by
  let s := face 1 5 + face 1 3
  exact ((h.on_base 1).trail (show Trail core (face 1) s 5
    [15,29,44,58,72,56,55,54,53,38,23,11,3] 3 by unfold s; decide +kernel))

set_option maxRecDepth 8192 in
theorem line23 (h : Bounds H) : linked H 2 3 5 := by
  let s := face 2 3 + face 2 5
  exact ((h.on_base 2).trail (show Trail core (face 2) s 3
    [11,23,38,53,54,55,56,72,58,44,29,15,5] 5 by unfold s; decide +kernel))

set_option maxRecDepth 8192 in
theorem line24 (h : Bounds H) : linked H 2 3 1 := by
  let s := face 2 3 + face 2 1
  have a := ((h.on_base 2).trail (show Trail core (face 2) s 3
    [9,21,35,49,64,79] (baseEnd 3) by unfold s; decide +kernel))
  have b := ((h.on_base 2).trail (show Trail core (face 2) s 1
    [15,30,44,28,42,41,55,70,85] (baseEnd 9) by unfold s; decide +kernel))
  exact a.trans ((via h 2 3 9 (s := s) (by unfold s post; decide +kernel)).trans b.symm)

set_option maxRecDepth 8192 in
theorem line33 (h : Bounds H) : linked H 3 1 3 := by
  let s := face 3 1 + face 3 3
  have a := ((h.on_base 3).trail (show Trail core (face 3) s 1
    [15,30,44,28,42,41,55,70,85] (baseEnd 9) by unfold s; decide +kernel))
  have b := ((h.on_base 3).trail (show Trail core (face 3) s 3
    [9,21,35,49,64,79] (baseEnd 3) by unfold s; decide +kernel))
  exact a.trans ((via h 3 9 3 (s := s) (by unfold s post; decide +kernel)).trans b.symm)

set_option maxRecDepth 8192 in
theorem line34 (h : Bounds H) : linked H 3 1 4 := by
  let s := face 3 1 + face 3 4
  have a := ((h.on_base 3).trail (show Trail core (face 3) s 1
    [7,17,32,33,19,35,50,51,52,67,82] (baseEnd 6) by unfold s; decide +kernel))
  have b := ((h.on_base 3).trail (show Trail core (face 3) s 4
    [13,26,41,56,57,58,73,88] (baseEnd 12) by unfold s; decide +kernel))
  exact a.trans ((via h 3 6 12 (s := s) (by unfold s post; decide +kernel)).trans b.symm)


end
end FourColor.Augment.Local.Port.Vertex.Spin
