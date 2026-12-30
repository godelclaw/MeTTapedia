import MettapediaFourColor.LocalPortLoomTree

/-!
# A six-cycle of colour patterns on twenty-one vertices
-/
namespace FourColor.Augment.Local.Port.Vertex.Loom
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open Cube Binary
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

namespace Hexagon

abbrev V := Fin 21

/-- Edges remaining after lifting out the six short diagonals
and deleting the edge between 4 and 12. -/
def body : Edges V :=
  [(0,2), (0,3), (0,4), (0,5), (0,6), (1,6), (1,7), (1,8),
   (1,9), (2,3), (2,10), (3,4), (3,10), (3,11), (4,5), (4,11),
   (5,6), (5,12), (5,13), (6,7), (6,13), (7,8), (7,15), (8,9),
   (8,15), (8,16), (8,17), (9,10), (9,17), (10,11), (10,17), (10,18),
   (11,12), (11,18), (11,19), (11,20), (12,13), (12,20), (13,14), (13,20),
   (14,19), (14,20), (15,16), (15,19), (16,17), (16,18), (16,19), (17,18),
   (18,19), (19,20)]

def row : Fin 6 → V → Colour :=
  ![
    ![0,1,2,1,3,1,3,0,3,0,3,2,3,2,1,2,0,2,1,3,0],
    ![0,1,2,1,3,2,3,0,3,0,3,2,3,1,2,1,0,2,1,3,0],
    ![0,1,2,1,3,2,3,2,3,0,3,0,3,1,0,1,0,2,1,3,2],
    ![0,1,2,1,3,2,3,2,3,0,3,0,3,1,0,1,0,1,2,3,2],
    ![0,1,2,1,3,2,3,0,3,0,3,2,3,1,2,1,2,1,0,3,0],
    ![0,1,2,1,3,1,3,0,3,0,3,2,3,2,1,2,1,2,0,3,0]]

def turn : Fin 6 → Axis → Fin 6 :=
  ![
    ![1,0,5],
    ![0,2,1],
    ![3,1,2],
    ![2,4,3],
    ![5,3,4],
    ![4,5,0]]

def root : Fin 6 → Axis → Fin 3 → V :=
  ![
    ![![4,1,5],![4,0,0],![4,0,16]],
    ![![4,1,5],![4,0,7],![4,0,0]],
    ![![4,1,17],![4,0,7],![4,0,0]],
    ![![4,1,17],![4,0,7],![4,0,0]],
    ![![4,1,5],![4,0,7],![4,0,0]],
    ![![4,1,5],![4,0,0],![4,0,16]]]

def parent : Fin 6 → Axis → V → V :=
  ![
    ![
    ![4,1,1,2,4,5,0,6,7,8,9,3,20,5,13,14,8,18,11,16,19],
    ![0,6,0,4,4,4,5,15,1,2,3,20,5,7,19,16,17,9,10,18,13],
    ![0,0,10,0,4,0,13,1,17,1,11,4,11,12,7,19,16,10,16,11,14]],
    ![
    ![4,1,1,2,4,5,0,6,7,8,9,3,20,5,13,14,8,18,11,16,19],
    ![0,8,0,4,4,0,1,7,15,2,3,20,13,6,7,19,17,9,10,18,14],
    ![0,0,10,0,4,4,5,1,17,1,11,4,11,7,19,7,15,10,16,11,13]],
    ![
    ![4,1,1,2,4,13,0,1,9,10,11,4,11,7,19,7,19,17,17,11,13],
    ![0,8,0,4,4,0,1,7,15,2,3,20,13,6,7,19,17,9,10,18,14],
    ![0,0,10,0,4,4,5,6,7,1,17,3,5,14,15,16,18,8,11,20,12]],
    ![
    ![4,1,1,2,4,13,0,1,9,10,11,4,11,7,19,7,19,17,17,11,13],
    ![0,8,0,4,4,0,1,7,17,2,3,20,13,6,7,8,18,10,11,15,14],
    ![0,0,10,0,4,4,5,6,7,1,18,3,5,14,15,16,17,9,19,20,12]],
    ![
    ![4,1,1,2,4,5,0,6,7,8,9,3,20,5,13,14,15,16,10,18,19],
    ![0,8,0,4,4,0,1,7,17,2,3,20,13,6,7,8,18,10,11,15,14],
    ![0,0,10,0,4,4,5,1,16,1,11,4,11,7,19,7,19,9,17,11,13]],
    ![
    ![4,1,1,2,4,5,0,6,7,8,9,3,20,5,13,14,15,16,10,18,19],
    ![0,6,0,4,4,4,5,13,1,2,3,18,5,20,19,7,8,9,17,16,11],
    ![0,0,10,0,4,0,13,1,17,1,11,4,11,12,7,19,16,10,16,11,14]]]

def depth : ℕ := 10

def support : Frame V Bool :=
  ⟨body, fun i => if i then ⟨(6,19),(13,14),(7,15)⟩ else ⟨(6,10),(0,2),(1,9)⟩⟩

instance : DecidableRel support.short.Adj := by
  intro i j
  change Decidable (i ≠ j ∧ (edgeSet _ _ i j ∨ edgeSet _ _ j i))
  unfold edgeSet
  infer_instance

instance (t u : V → Colour) (h : Axis) (f : V → V) (r : Fin 3 → V) (d : ℕ) :
    Decidable (Aligned support.short t u h f r d) := by
  unfold Aligned Within
  infer_instance

theorem forest : ∀ k h, Aligned support.short (row k) (row (turn k h)) h
    (parent k h) (root k h) depth := by decide +kernel

theorem certificate (k : Fin 6) (h : Axis) :
    ∃ f r d, Aligned support.short (row k) (row (turn k h)) h f r d :=
  ⟨_,_,_,forest k h⟩

end Hexagon

end
end FourColor.Augment.Local.Port.Vertex.Loom
