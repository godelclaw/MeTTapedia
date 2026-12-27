import MettapediaFourColor.StraightFrozen

/-!
# Reopening the same exterior makes two different exchanges sufficient
-/
namespace FourColor.Augment.Local.Straight
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

open FourColor.Augment.Local.Port
attribute [local instance] Classical.propDecidable
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {V : Type} {H : SimpleGraph V} {p q : V → Ink} {d : Ink}

namespace Rigid

namespace Seventeen

def start := field ∘ label

def first : Fin 15 → Ink :=
  ![(1,0),(0,0),(0,1),(0,0),(0,1),(0,0),(0,1),(1,0),(1,1),(1,0),(1,1),(0,0),(1,1),(0,0),(0,1)]

def last : Fin 15 → Ink :=
  ![(0,1),(0,0),(0,1),(0,0),(1,0),(0,0),(0,1),(1,0),(1,1),(1,0),(1,1),(0,0),(1,1),(0,0),(0,1)]

theorem proper : Vertex.Proper outside start := by
  have h : ∀ i j, outside.Adj i j → start i ≠ start j := by decide +kernel
  exact fun _ _ => h _ _

theorem three : rim.Links start := by
  constructor
  · left
    exact reaches (H := outside) (p := start) (d := (0,1)) (r := 6)
      (ps := [(0,4),(4,11),(11,14),(14,13),(13,6)])
      (by simp only [Attached]; decide +kernel) (by decide +kernel)
  · right
    exact reaches (H := outside) (p := start) (d := (0,1)) (r := 3)
      (ps := [(7,8),(8,9),(9,10),(10,3)])
      (by simp only [Attached]; decide +kernel) (by decide +kernel)
  · exact reaches (H := outside) (p := start) (d := (1,0)) (r := 6)
      (ps := [(2,10),(10,4),(4,12),(12,6)])
      (by simp only [Attached]; decide +kernel) (by decide +kernel)

theorem one_split_fails : ¬rim.Rescue start :=
  fun h => (Window.aligned_test proper (s := rim) ⟨rfl,rfl⟩ ⟨rfl,rfl⟩).mp h three

theorem first_swap : Vertex.Step outside start first := by
  apply step (d := (1,0)) 0 [(3,0),(5,0)]
  · simp only [Attached]; decide +kernel
  all_goals decide +kernel

theorem second_swap : Vertex.Step outside first last := by
  apply step (d := (1,1)) 0 [(4,0)]
  · simp only [Attached]; decide +kernel
  all_goals decide +kernel

theorem reopened : Vertex.Route outside start last ∧ Vertex.Proper outside last ∧
    rim.Fit last (1,0) (1,1) := by
  have path : Vertex.Route outside start last := .tail (.single first_swap) second_swap
  refine ⟨path,Vertex.route_proper proper path,?_⟩
  unfold Window.Fit
  decide +kernel

end Seventeen

end Rigid

end
end FourColor.Augment.Local.Straight
