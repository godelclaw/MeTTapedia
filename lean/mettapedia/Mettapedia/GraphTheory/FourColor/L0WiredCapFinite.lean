import Mettapedia.GraphTheory.FourColor.L0WiredCapData
import Mettapedia.GraphTheory.FourColor.L0CanonicalObstruction

/-! # A finite exchange check retaining the complete seven-vertex cap

This is the finite part of a proposed physical exchange. A state retains
all fourteen cap edge/port colours and all seven ordered outside colours.
Selections must be active and closed at every retained star, at the four
seams, and under the same supplied outside matching. A subsequent state
retains the entire switched observation. The physical lifting and native
recognition obligations are separate from this finite check.
-/

namespace Mettapedia.GraphTheory.FourColor.L0WiredCapFinite

open Color L0WiredCapData L0CanonicalObstruction

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

abbrev Col := Fin 3
abbrev Obs := Fin 21

def palette : Col → Color := ![red,blue,purple]

def readDecimal (s : ByteArray) (start width : Nat) : Nat :=
  (List.range width).foldl (fun value i =>
    10*value + (s[start+i]?.getD 0).toNat) 0

def star : Fin 7 → Fin 3 → Fin 14 :=
  ![![0,1,2],![0,3,4],![3,5,6],![1,7,8],![8,9,10],![9,11,12],![2,11,13]]

def ProperKnown (c : Fin 14 → Col) : Prop :=
  ∀ v : Fin 7, Function.Injective (fun i => c (star v i))

instance (c : Fin 14 → Col) : Decidable (ProperKnown c) := by
  unfold ProperKnown Function.Injective
  infer_instance

def pairColours : Fin 3 → Col × Col := ![(0,1),(0,2),(1,2)]

def active (p : Fin 3) (a : Col) : Prop :=
  a = (pairColours p).1 ∨ a = (pairColours p).2

instance (p : Fin 3) (a : Col) : Decidable (active p a) := by
  unfold active;infer_instance

def swap (p : Fin 3) (a : Col) : Col :=
  if a = (pairColours p).1 then (pairColours p).2
  else if a = (pairColours p).2 then (pairColours p).1 else a

def Noncrossing (m : Fin 7 → Fin 7) : Prop :=
  ∀ a b : Fin 7, ¬ (min a (m a) < min b (m b) ∧
    min b (m b) < max a (m a) ∧ max a (m a) < max b (m b))

instance (m : Fin 7 → Fin 7) : Decidable (Noncrossing m) := by
  unfold Noncrossing;infer_instance

def seamKnown : Fin 4 → Obs := ![13,12,6,4]
def seamOutside : Fin 4 → Obs := ![14,15,19,20]


end Mettapedia.GraphTheory.FourColor.L0WiredCapFinite
