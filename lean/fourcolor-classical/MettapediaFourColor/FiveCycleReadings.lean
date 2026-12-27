import MettapediaFourColor.FiveCycleChoice
import MettapediaFourColor.BirkhoffFiveBasis

/-!
# Recognizing cone, fan and equality witnesses in the ten traces
-/
namespace FourColor.FiveCycleChoice

open Color KempeBoundarySplit KempeMatchingChromogram
open Fin.NatCast Fin.CommRing

open BirkhoffFiveBasis

def Reading (c : Fin 5 → Color) := trace (List.ofFn c)

def Names (c : Fin 5 → Color) (a b : Fin 5) : Prop :=
  ∃ g : EdgePerm, (Reading c).map g = word a b

def ShapeA (c : Fin 5 → Color) (i : Fin 5) : Prop :=
  (∀ j, RootDifferent c j → j = i) ∧
  (∀ j, c (j-1) = c (j+1) → i = j-2 ∨ i = j+2) ∧ Names c (i-1) i

def ShapeB (c : Fin 5 → Color) (i : Fin 5) : Prop :=
  ¬ Cone c ∧ (∀ j, RootDifferent c j → i = j ∨ i = j-2 ∨ i = j+2) ∧
  (∀ j, c (j-1) = c (j+1) → j = i) ∧ Names c (i-2) (i+1)

instance (c : Fin 5 → Color) (i : Fin 5) : Decidable (ShapeA c i) := by
  unfold ShapeA Names
  infer_instance

instance (c : Fin 5 → Color) (i : Fin 5) : Decidable (ShapeB c i) := by
  unfold ShapeB Names
  infer_instance

set_option maxHeartbeats 1600000 in
-- A cycle has five ordered vertex colours. Only proper readings enter.
theorem classify : ∀ c : Fin 5 → Color, Proper c → ∃ i, ShapeA c i ∨ ShapeB c i := by
  decide +kernel

end FourColor.FiveCycleChoice
