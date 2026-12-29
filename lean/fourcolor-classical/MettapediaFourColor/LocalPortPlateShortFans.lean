import MettapediaFourColor.LocalPortPlateBlank
import MettapediaFourColor.LocalPortTollDisk
import MettapediaFourColor.LocalPortTollGrow

/-!
# Three fives at a six and four at a seven with mobile vacancies
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.Plate
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord Height.Flood
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {P : Plate} {z : P.Label → W} {j : P.Cell} {entry exit : List (Pick P.k)}
  {s t : Finset W} {p q : W → Ink}

open Fin.NatCast ExceptionalCoreCollision Moment EvenWheelBoundaryReading

variable [Finite W] (geo : WheelGeometricDomain.Data R)
include geo in
theorem Outline.keep {U : List P.Cell} (a : P.Outline R U z)
    (rest : List P.Cell) (cover : P.grows U rest = true) (b : P.Cell) :
    ∃ w, P.Chart R w ∧ w (P.base b) = z (P.base b) := by
  induction rest generalizing U z with
  | nil =>
    simp only [grows,List.all_eq_true,List.mem_finRange,decide_eq_true_eq,true_implies] at cover
    exact ⟨z,⟨a.size,fun c => a.turn c (cover c)⟩,rfl⟩
  | cons c rest ih =>
    simp only [grows,Bool.and_eq_true,decide_eq_true_eq] at cover
    obtain ⟨w,u,g⟩ := a.extend geo cover.1
    obtain ⟨p,h,l⟩ := ih u cover.2
    exact ⟨p,h,l.trans (g _ (.inl ⟨_,rfl⟩))⟩

namespace RowThree

def frame : Plate where
  n := 4
  k := 7
  long := by decide
  row := ![[1,10,9,8,3,2],
           [10,0,2,5,4],
           [5,1,0,3,6],
           [6,2,0,8,7]]
  positive := by decide +kernel

theorem room : frame.Boundary := by decide +kernel

theorem joined : frame.Joined :=
  Junction.connectedVia frame (0 : Fin 4) (by decide +kernel)

def order : List (Fin 4) := [0,1,2,3]

set_option maxHeartbeats 2400000 in
-- Check the bounded ring closure with all proper inputs.
theorem blank : frame.Blank := by
  refine ⟨frame.steps [] order,by decide +kernel,fun w h => ?_⟩
  exact follow (k := 6) [] (frame.steps [] order) 8
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    w h ⟨fun _ => 0,by simp [Pick.Holds]⟩

theorem grow : frame.grows ([0] : List (Fin 4)) ([1,2,3] : List (Fin 4)) =
    true := by decide +kernel

include geo in
theorem supply {x : W} {r : Fin 6 → W} (dx : G.degree x = 6) (o : RimAt R x r)
    (f : ∀ i : Fin 6, i.val + 3 < 6 → G.degree (r i) = 5) :
    ∃ z, frame.Chart R z ∧ z (frame.base (0 : Fin 4)) = x := by
  let z : Fin 11 → W := ![x,r 0,r 1,r 2,x,x,x,x,r 3,r 4,r 5]
  have init : frame.Outline R ([0] : List (Fin 4)) z := by
    constructor
    · intro c
      change Fin 4 at c
      fin_cases c
      exacts [dx,f 0 (by decide),
        f 1 (by decide),
        f 2 (by decide)]
    intro c e i
    simp only [List.mem_singleton] at e
    subst c
    change Fin 6 at i
    fin_cases i
    exacts [o.order 5,o.order 4,o.order 3,o.order 2,o.order 1,o.order 0]
  exact init.keep geo _ grow _

end RowThree

namespace RowFour

def frame : Plate where
  n := 5
  k := 8
  long := by decide
  row := ![[1,12,11,10,4,3,2],
           [12,0,2,6,5],
           [6,1,0,3,7],
           [7,2,0,4,8],
           [8,3,0,10,9]]
  positive := by decide +kernel

theorem room : frame.Boundary := by decide +kernel

theorem joined : frame.Joined :=
  Junction.connectedVia frame (0 : Fin 5) (by decide +kernel)

def order : List (Fin 5) := [0,1,2,3,4]

set_option maxHeartbeats 2400000 in
-- Check the bounded ring closure with all proper inputs.
theorem blank : frame.Blank := by
  refine ⟨frame.steps [] order,by decide +kernel,fun w h => ?_⟩
  exact follow (k := 7) [] (frame.steps [] order) 8
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    w h ⟨fun _ => 0,by simp [Pick.Holds]⟩

theorem grow : frame.grows ([0] : List (Fin 5)) ([1,2,3,4] : List (Fin 5)) =
    true := by decide +kernel

include geo in
theorem supply {x : W} {r : Fin 7 → W} (dx : G.degree x = 7) (o : RimAt R x r)
    (f : ∀ i : Fin 7, i.val + 3 < 7 → G.degree (r i) = 5) :
    ∃ z, frame.Chart R z ∧ z (frame.base (0 : Fin 5)) = x := by
  let z : Fin 13 → W := ![x,r 0,r 1,r 2,r 3,x,x,x,x,x,r 4,r 5,r 6]
  have init : frame.Outline R ([0] : List (Fin 5)) z := by
    constructor
    · intro c
      change Fin 5 at c
      fin_cases c
      exacts [dx,f 0 (by decide),
        f 1 (by decide),
        f 2 (by decide),
        f 3 (by decide)]
    intro c e i
    simp only [List.mem_singleton] at e
    subst c
    change Fin 7 at i
    fin_cases i
    exacts [o.order 6,o.order 5,o.order 4,o.order 3,o.order 2,o.order 1,o.order 0]
  exact init.keep geo _ grow _

end RowFour

end
end FourColor.Augment.Local.Port.Wheel.Parallel.Plate
