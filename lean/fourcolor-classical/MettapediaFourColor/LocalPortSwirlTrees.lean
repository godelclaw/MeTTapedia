import MettapediaFourColor.LocalPortSwirlPaint

/-!
# The changed sites really form one connected component
-/
namespace FourColor.Augment.Local.Port.Vertex.Swirl
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Tally Tally.Triad

open Cube Loom
open Spin (wire Stable pull Solitary)
open Port.Dual Binary.Restore
variable {H : SimpleGraph Pt} {u v : Pt} {p q : Pt → Ink}

def tree : Fin 4 → Edges Pt := ![
  [
    (1,15), (15,14), (15,30), (30,16), (30,44), (16,17), (16,31), (44,43), (31,60),
    (43,42), (60,75), (75,61), (75,74), (61,76), (76,105), (105,104), (105,120),
    (104,103), (120,135), (103,117), (135,149), (117,131), (149,133), (149,164),
    (131,146), (164,163), (146,162), (162,176), (176,160), (176,191), (160,174),
    (191,190), (191,192), (174,173), (174,189), (190,206), (192,193), (193,194),
    (193,209), (194,180)],
  [
    (4,13), (13,14), (13,26), (14,28), (26,41), (28,43), (41,40), (43,57), (40,39),
    (57,72), (39,24), (72,71), (72,73), (71,85), (85,100), (100,101), (100,114),
    (101,102), (114,128), (102,117), (117,132), (132,146), (146,130), (146,161),
    (130,144), (161,176), (144,159), (176,177), (159,174), (177,163), (177,192),
    (174,188), (163,148), (163,179), (148,149), (179,194), (149,150), (194,195),
    (150,136), (136,151)],
  [
    (2,7), (7,6), (7,18), (18,19), (18,32), (19,20), (19,34), (32,46), (34,48), (46,62),
    (62,77), (77,91), (91,106), (106,121), (121,136), (136,152), (136,165), (165,149),
    (149,134), (134,119), (119,118), (118,117), (117,116), (116,101), (101,86), (86,72),
    (86,85), (72,56), (72,58), (85,70), (85,99), (58,43), (58,59), (99,114), (59,45),
    (114,129), (129,144), (144,145), (145,146), (146,147)],
  [
    (5,15), (15,6), (15,29), (6,16), (29,44), (44,43), (44,59), (43,42), (59,60),
    (42,27), (60,46), (46,47), (46,61), (61,90), (90,105), (105,119), (119,133),
    (133,149), (149,135), (149,164), (135,106), (106,107), (107,108), (108,109),
    (109,95), (95,81), (81,66), (81,82), (66,49), (82,68), (82,97), (49,34), (97,111),
    (111,125), (125,140), (140,156)]]

theorem nodes : ∀ i x, before i x ≠ after i x →
    x ∈ [atRim i 0] ∨ x ∈ (tree i).map Prod.snd := by decide +kernel

set_option maxRecDepth 8192 in
theorem grow : ∀ i, Spin.Grow core (before i) (change i) [atRim i 0] (tree i) :=
  by decide +kernel

theorem draw (h : Bounds H) (i : Fin 4) : Spin.Draw H (before i) id core (before i) :=
  ⟨rfl,fun _ _ l => h.lower l⟩

theorem active : ∀ i, before i (atRim i 0) ≠ after i (atRim i 0) := by decide +kernel

theorem single (h : Bounds H) (i : Fin 4) : Vertex.Step H (before i) (after i) := by
  refine ⟨_,(round h i).1,_,one_component (proper h i) (round h i)
    (x := atRim i 0) (active i) ?_⟩
  intro j hj
  apply (draw h i).grow (grow i) _ (nodes i j hj)
  intro k hk
  rw [List.mem_singleton.mp hk]
  exact Reachable.refl _


end
end FourColor.Augment.Local.Port.Vertex.Swirl
