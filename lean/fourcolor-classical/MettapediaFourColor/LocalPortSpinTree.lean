import MettapediaFourColor.LocalPortSpinRead

/-!
# Trees for the moving components
-/
namespace FourColor.Augment.Local.Port.Vertex.Spin
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
open Cube Loom

/-- A parent precedes its child in each tree. -/
def roots : Fin 4 → Edges Base :=
  ![[
  (1,15), (15,14), (15,30), (30,16), (30,44), (16,17), (16,31), (44,43), (31,60),
  (43,42)],
  [
  (4,13), (13,14), (13,26), (14,28), (26,41), (28,43), (41,40), (43,57), (40,39),
  (39,24)],
  [
  (2,7), (7,6), (7,18), (18,19), (18,32), (19,20), (19,34), (32,46), (34,48), (46,62),
  (46,75), (48,63), (62,76), (75,59), (75,89), (63,78), (59,45), (59,58), (89,88),
  (58,43), (88,87), (87,86), (86,71), (71,56)],
  [
  (5,15), (15,6), (15,29), (6,16), (29,44), (44,43), (44,59), (43,42), (59,60), (59,74),
  (42,27), (60,46), (74,89), (46,47), (89,90), (47,63), (90,76), (63,49), (63,77),
  (49,34), (49,65), (65,66), (65,79), (66,81)]]

def entry : Fin 4 → List Band :=
  ![[],[],[0, 2, 10, 11, 12, 13],[0, 1, 3, 5, 13, 14]]

def forest : Fin 4 → Edges Band :=
  ![[],[],[
  (0,29), (2,17), (10,25), (29,43), (17,16), (17,32), (25,40), (43,42), (16,30),
  (40,41)],[
  (1,17), (5,20), (13,28), (17,31), (20,19), (20,35), (28,43), (31,30), (19,33),
  (43,44)]]

theorem base_nodes : ∀ i x, face i x ≠ nextFace i x →
    x ∈ [rowAt i 0] ∨ x ∈ (roots i).map Prod.snd := by decide +kernel

theorem grew_here : ∀ i x, x ∈ entry i →
    ∃ a : Seam, x = start a ∧ face i (baseEnd a) ≠ nextFace i (baseEnd a) := by
  decide +kernel

theorem band_nodes : ∀ i x, segment i x ≠ nextSegment i x →
    later x ∈ (forest i).map Prod.snd := by decide +kernel

set_option maxRecDepth 8192 in
theorem grow_on_band : ∀ i, Grow strip (bandColour i) (change i) (entry i) (forest i) :=
  by decide +kernel

set_option maxRecDepth 8192 in
theorem grow_on_base : ∀ i, Grow core (face i) (change i) [rowAt i 0] (roots i) :=
  by decide +kernel

end
end FourColor.Augment.Local.Port.Vertex.Spin
