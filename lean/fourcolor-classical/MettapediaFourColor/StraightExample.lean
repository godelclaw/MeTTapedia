import MettapediaFourColor.StraightTrees

/-!
# An exterior with two identifications and a frozen colouring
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

/-- Neighbour lists in the order acefgiklmnopq. -/
def foldedRows : Fin 13 → List (Fin 13) :=
  ![[1,2,3,4,6,7],[0,4,5,6,10,11],[0,3,7,8],[0,2,4,8],
    [0,1,3,8,9,10],[1,10,11],[0,1,7,11,12],[0,2,6,8,9,12],
    [2,3,4,7,9],[4,7,8,10,12],[1,4,5,9,11,12],[1,5,6,10,12],
    [6,7,9,10,11]]

def folded : SimpleGraph (Fin 13) where
  Adj i j := j ∈ foldedRows i
  symm := by
    have h : ∀ i j, j ∈ foldedRows i → i ∈ foldedRows j := by decide +kernel
    exact ⟨fun i j => h i j⟩
  loopless := by
    have h : ∀ i, i ∉ foldedRows i := by decide +kernel
    exact ⟨h⟩

instance : DecidableRel folded.Adj := fun i j =>
  inferInstanceAs (Decidable (j ∈ foldedRows i))

/-- Neighbour lists in the order bdefghijklmnopq. -/
def outsideRows : Fin 15 → List (Fin 15) :=
  ![[3,4,5],[2,7,8,9],[1,3,9,10],[0,2,4,10],
    [0,3,5,10,11,12],[0,4,6,12],[5,7,12,13],[1,6,8,13],
    [1,7,9,13,14],[1,2,8,10,11,14],[2,3,4,9,11],[4,9,10,12,14],
    [4,5,6,11,13,14],[6,7,8,12,14],[8,9,11,12,13]]

def outside : SimpleGraph (Fin 15) where
  Adj i j := j ∈ outsideRows i
  symm := by
    have h : ∀ i j, j ∈ outsideRows i → i ∈ outsideRows j := by decide +kernel
    exact ⟨fun i j => h i j⟩
  loopless := by
    have h : ∀ i, i ∉ outsideRows i := by decide +kernel
    exact ⟨h⟩

instance : DecidableRel outside.Adj := fun i j =>
  inferInstanceAs (Decidable (j ∈ outsideRows i))

/-- Identify b with d, and h with j. -/
def label : Fin 15 → Fin 13 :=
  ![0,0,2,3,4,1,5,1,6,7,8,9,10,11,12]

theorem projected : outside.map label = folded := by
  ext i j
  change (i ≠ j ∧ ∃ x y, outside.Adj x y ∧ label x = i ∧ label y = j) ↔ folded.Adj i j
  exact (show ∀ i j, (i ≠ j ∧ ∃ x y, outside.Adj x y ∧ label x = i ∧ label y = j) ↔
    folded.Adj i j by decide +kernel) i j

def rim : Window outside where
  u := 0
  j := 5
  b := 6
  k := 7
  v := 1
  z := 2
  w := 3
  uj := by decide
  jb := by decide
  bk := by decide
  kv := by decide
  vz := by decide
  zw := by decide
  wu := by decide

def field : Fin 13 → Ink :=
  ![(0,0),(1,0),(0,1),(1,0),(0,1),(0,1),(1,1),(1,0),(1,1),(0,0),(1,1),(0,0),(0,1)]

theorem valid : Vertex.Proper folded field := by
  have h : ∀ i j, folded.Adj i j → field i ≠ field j := by decide +kernel
  exact fun _ _ => h _ _

theorem bad : ¬rim.Fill (field ∘ label) := by
  unfold Window.Fill Window.Fit
  decide +kernel

end Seventeen

end Rigid

end
end FourColor.Augment.Local.Straight
