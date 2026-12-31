import MettapediaFourColor.LocalDoorMoves

/-!
# Four repairs for a diamond with two folded caps

Each panel reserves six sites, in the order pole, left rail, right
rail, near end, middle and far end. For unequal rails the pole is
unused. With equal rails we retain both the pole and the whole triangle
of colours of the interior path. Adding the edge between the ends
makes the repair valid when a path folds back in the middle.
The first vector on each line colours the diamond. The other two give
the two caps. A permutation lists the new images of 0,1,2,3 in order.
-/
namespace FourColor.Augment.Local.Port.Door
open SimpleGraph
set_option backward.isDefEq.respectTransparency false
abbrev Pocket := Fin 6
def Pole : Panel Unit := fun x y a b p =>
  p () ≠ x ∧ p () ≠ y ∧ p () ≠ a ∧ p () ≠ b

def Table (split : Bool) : Panel Pocket := fun x y a b p =>
  p 1 ≠ x ∧ p 1 ≠ a ∧ p 2 ≠ y ∧ p 2 ≠ b ∧
  p 3 ≠ a ∧ p 3 ≠ b ∧ p 5 ≠ x ∧ p 5 ≠ y ∧
  p 1 ≠ p 3 ∧ p 1 ≠ p 4 ∧ p 1 ≠ p 5 ∧
  p 2 ≠ p 3 ∧ p 2 ≠ p 4 ∧ p 2 ≠ p 5 ∧
  p 3 ≠ p 4 ∧ p 4 ≠ p 5 ∧
  (split = false → p 3 ≠ p 5 ∧ Pole x y a b (fun _ => p 0))

def seed (north split : Bool) : Pocket → C :=
  if split then ![0,2,1,3,0,3]
  else if north then ![3,3,3,0,2,1] else ![3,3,3,0,1,2]

def fixed : Stem := ![0,0,1,2,1,2,1,2,0,3]

def init (a b : Bool) : Field Pocket Pocket :=
  ⟨fixed,seed true a,seed false b⟩

private noncomputable def perm (f : C → C) (h : ∀ i j, f i = f j → i = j) : Perm :=
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun _ _ => h _ _,rfl⟩)

set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 128
private instance (x y : Bool) (w : Field Pocket Pocket) :
    Decidable (Valid (Table x) (Table y) w) := by
  unfold Valid Core Table Pole
  infer_instance

private instance (σ : Perm) (w z : Field Pocket Pocket) : Decidable (Changes σ w z) := by
  unfold Changes Mix
  infer_instance

private instance (w : Field Pocket Pocket) : Decidable (Closed w) := by
  unfold Closed
  infer_instance

theorem scripts (a b : Bool) : Escape (Table a) (Table b) 3 (init a b) := by
  cases a <;> cases b
  · refine .step (q := ⟨![0,0,1,3,1,2,1,3,0,2],![3,3,3,0,2,1],![2,2,2,0,1,3]⟩)
      (perm ![0,1,3,2] (by decide)) ?_ ?_ ?_
    · decide
    · decide
    refine .step (q := ⟨![0,1,2,3,1,0,2,3,1,0],![3,3,3,1,0,2],![2,2,2,0,1,3]⟩)
      (perm ![1,2,0,3] (by decide)) ?_ ?_ ?_
    · decide
    · decide
    exact .stop (by decide) (by decide)
  · refine .step (q := ⟨![0,0,1,3,1,2,1,3,0,2],![3,3,3,0,2,1],![0,3,1,2,0,2]⟩)
      (perm ![0,1,3,2] (by decide)) ?_ ?_ ?_
    · decide
    · decide
    refine .step (q := ⟨![0,1,3,2,1,0,3,2,1,0],![2,2,2,1,0,3],![0,3,3,0,1,2]⟩)
      (perm ![1,3,0,2] (by decide)) ?_ ?_ ?_
    · decide
    · decide
    exact .stop (by decide) (by decide)
  · refine .step (q := ⟨![0,0,1,3,1,2,1,3,0,2],![0,2,1,3,0,3],![2,2,2,0,1,3]⟩)
      (perm ![0,1,3,2] (by decide)) ?_ ?_ ?_
    · decide
    · decide
    refine .step (q := ⟨![2,2,1,3,1,3,1,0,0,2],![0,3,1,0,2,0],![3,3,3,2,1,0]⟩)
      (perm ![2,1,3,0] (by decide)) ?_ ?_ ?_
    · decide
    · decide
    refine .step (q := ⟨![3,2,2,1,2,3,1,0,0,3],![0,1,1,0,2,0],![1,1,1,3,2,0]⟩)
      (perm ![0,2,3,1] (by decide)) ?_ ?_ ?_
    · decide
    · decide
    exact .stop (by decide) (by decide)
  · refine .step (q := ⟨![0,0,1,2,1,3,1,2,0,3],![0,2,2,0,1,3],![0,2,1,3,0,3]⟩)
      (perm ![1,2,3,0] (by decide)) ?_ ?_ ?_
    · decide
    · decide
    refine .step (q := ⟨![0,1,1,2,1,3,2,0,0,3],![0,2,2,0,1,3],![0,2,2,3,0,3]⟩)
      (perm ![1,2,0,3] (by decide)) ?_ ?_ ?_
    · decide
    · decide
    exact .stop (by decide) (by decide)
end FourColor.Augment.Local.Port.Door
