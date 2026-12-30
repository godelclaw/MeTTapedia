import MettapediaFourColor.LocalPortSwirlTrees

/-!
# The two links that prevent a one-step escape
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

def trails (i : Fin 4) (side : Bool) : List Pt :=
  (if side then ![
    [
      7, 18, 32, 46, 62, 77, 91, 106, 121, 150, 165, 151, 166, 195, 210, 196, 211, 212, 198,
      199, 214, 215, 201, 186, 172, 157, 158, 159, 145, 130, 116, 102, 88, 73, 58, 57, 56,
      41, 27, 13, 5],
        [
      15, 29, 44, 58, 74, 88, 103, 118, 133, 134, 135, 121, 137, 152, 167, 166, 181, 198,
      183, 169, 185, 201, 187, 172, 173, 158, 143, 127, 113, 99, 84, 70, 55, 54, 53, 38, 23,
      11, 3],
        [
      9, 21, 35, 49, 63, 78, 92, 107, 122, 137, 153, 154, 155, 156, 142, 143, 128, 113, 98,
      84, 69, 55, 41, 42, 28, 44, 30, 15, 1],
        [
      7, 17, 32, 33, 19, 35, 50, 51, 52, 69, 83, 98, 112, 126, 141, 142, 157, 171, 170, 155,
      139, 153, 152, 151, 165, 179, 163, 148, 147, 132, 118, 104, 89, 75, 58, 57, 56, 41,
      26, 13, 4]]
  else ![
    [
      9, 20, 35, 50, 51, 52, 69, 83, 98, 112, 126, 141, 142, 157, 173, 159, 160, 161, 162,
      148, 164, 179, 180, 151, 136, 150, 135, 106, 92, 77, 63, 46, 60, 59, 44, 28, 42, 41,
      26, 13, 4],
        [
      13, 27, 41, 56, 57, 58, 73, 88, 102, 116, 130, 145, 159, 158, 157, 172, 186, 201, 215,
      214, 199, 198, 212, 211, 196, 210, 195, 166, 151, 165, 150, 121, 106, 91, 77, 62, 46,
      32, 18, 7, 2],
        [
      11, 23, 38, 53, 54, 55, 70, 84, 99, 113, 127, 143, 158, 173, 172, 187, 201, 185, 169,
      183, 198, 181, 166, 167, 152, 137, 121, 135, 134, 133, 118, 103, 88, 74, 58, 44, 29,
      15, 5],
        [
      15, 30, 44, 28, 42, 41, 55, 69, 84, 98, 113, 128, 143, 142, 156, 155, 154, 153, 137,
      122, 107, 92, 78, 63, 49, 35, 21, 9, 3]]) i

def tip (i : Fin 4) (b : Bool) := atRim i (if b then 4 else 3)

set_option maxRecDepth 8192 in
theorem checked_paths : ∀ i b, Spin.Trail core (before i)
    (before i (atRim i 1) + before i (tip i b)) (atRim i 1) (trails i b) (tip i b) :=
  by decide +kernel

def linked (H : SimpleGraph Pt) (i : Fin 4) (x y : Pt) :=
  (Vertex.chains H (before i) (before i x + before i y)).Reachable x y

theorem linked.symm {i : Fin 4} (l : linked H i u v) : linked H i v u := by
  unfold linked
  rw [add_comm]
  exact Reachable.symm l

theorem reaches (h : Bounds H) (i : Fin 4) (b : Bool) : linked H i (atRim i 1) (tip i b) :=
  (draw h i).trail (checked_paths i b)

def chords (i : Fin 4) : Edges Pt := [(atRim i 1,tip i false),(atRim i 1,tip i true)]

theorem links (h : Bounds H) (i : Fin 4) {x y : Pt} (k : wire (chords i) x y) :
    linked H i x y := by
  simp only [wire,chords,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at k
  rcases k with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact reaches h i false
  · exact reaches h i true
  · exact (reaches h i false).symm
  · exact (reaches h i true).symm

end
end FourColor.Augment.Local.Port.Vertex.Swirl
