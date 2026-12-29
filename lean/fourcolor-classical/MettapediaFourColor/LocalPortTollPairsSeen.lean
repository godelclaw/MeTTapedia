import MettapediaFourColor.LocalPortTollGrow
import MettapediaFourColor.LocalPortTollRead
import MettapediaFourColor.LocalPortTollFork
import MettapediaFourColor.LocalPortTollBent
import MettapediaFourColor.LocalPortTollWrap

/-!
# A seven and a six determine the punctured disk
-/
namespace FourColor.Augment.Local.Straight.Surround.Toll
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open Port.Dual.Moment Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

open Port.Wheel.Parallel Plate
set_option maxRecDepth 8192
variable {W : Type} [Finite W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x : W} {r : Fin 7 → W} {s : Fin 6 → W}

omit [Finite W] in
theorem align (geo : WheelGeometricDomain.Data R) (a : RimAt R x r) (b : RimAt R (r 0) s)
    (start : s 0 = x) : RimAt R (r 0) ![x,r 6,s 2,s 3,s 4,r 1] := by
  have ab : s 5 = r 1 := (meet_first geo.triangular a b rfl start).symm
  have ba : s 1 = r 6 := meet_first geo.triangular b a start rfl
  have eq : ![x,r 6,s 2,s 3,s 4,r 1] = s := by
    funext i
    fin_cases i
    exacts [start.symm,ba.symm,rfl,rfl,rfl,ab.symm]
  rwa [eq]

namespace Fork

set_option maxHeartbeats 2400000 in
-- Normalise the rows and check their order of extension.
theorem supply (geo : WheelGeometricDomain.Data R) (a : RimAt R x r) (b : RimAt R (r 0) s)
    (start : s 0 = x)
    (dx : G.degree x = 7) (dr0 : G.degree (r 0) = 6)
    (dr1 : G.degree (r 1) = 6) (dr2 : G.degree (r 2) = 5)
    (dr6 : G.degree (r 6) = 5) (ds4 : G.degree (s 4) = 5) :
    ∃ z, frame.Chart R z := by
  have t := align geo a b start
  let z : Fin 16 → W := ![x,r 2,r 6,r 0,r 1,s 4,s 3,x,x,x,x,r 3,r 4,r 5,x,s 2]
  have h : frame.Outline R ([0, 3] : List (Fin 6)) z := by
    constructor
    · intro c
      change Fin 6 at c
      fin_cases c
      exacts [dx,dr2,dr6,dr0,dr1,ds4]
    intro c hc
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl|rfl
    · intro i
      change Fin 7 at i
      fin_cases i
      exacts [a.order 6,a.order 5,a.order 4,a.order 3,a.order 2,a.order 1,a.order 0]
    · intro i
      change Fin 6 at i
      fin_cases i
      exacts [t.order 5,t.order 4,t.order 3,t.order 2,t.order 1,t.order 0]
  exact h.complete geo (rest := ([1, 2, 4, 5] : List (Fin 6))) (by decide +kernel)

end Fork

namespace Bent

set_option maxHeartbeats 2400000 in
-- Normalise the rows and check their order of extension.
theorem supply (geo : WheelGeometricDomain.Data R) (a : RimAt R x r) (b : RimAt R (r 0) s)
    (start : s 0 = x)
    (dx : G.degree x = 7) (dr0 : G.degree (r 0) = 6)
    (dr1 : G.degree (r 1) = 6) (dr4 : G.degree (r 4) = 5)
    (dr5 : G.degree (r 5) = 6) (dr6 : G.degree (r 6) = 5)
    (ds4 : G.degree (s 4) = 5) :
    ∃ z, frame.Chart R z := by
  have t := align geo a b start
  let z : Fin 18 → W := ![x,r 4,r 6,r 0,r 1,r 5,s 4,s 3,x,x,x,r 2,r 3,x,x,x,x,s 2]
  have h : frame.Outline R ([0, 3] : List (Fin 7)) z := by
    constructor
    · intro c
      change Fin 7 at c
      fin_cases c
      exacts [dx,dr4,dr6,dr0,dr1,dr5,ds4]
    intro c hc
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl|rfl
    · intro i
      change Fin 7 at i
      fin_cases i
      exacts [a.order 6,a.order 5,a.order 4,a.order 3,a.order 2,a.order 1,a.order 0]
    · intro i
      change Fin 6 at i
      fin_cases i
      exacts [t.order 5,t.order 4,t.order 3,t.order 2,t.order 1,t.order 0]
  exact h.complete geo (rest := ([1, 2, 4, 5, 6] : List (Fin 7))) (by decide +kernel)

end Bent

namespace Wrap

set_option maxHeartbeats 2400000 in
-- Normalise the rows and check their order of extension.
theorem supply (geo : WheelGeometricDomain.Data R) (a : RimAt R x r) (b : RimAt R (r 0) s)
    (start : s 0 = x)
    (dx : G.degree x = 7) (dr0 : G.degree (r 0) = 6)
    (dr1 : G.degree (r 1) = 6) (dr2 : G.degree (r 2) = 5)
    (dr6 : G.degree (r 6) = 5) (ds2 : G.degree (s 2) = 6)
    (ds3 : G.degree (s 3) = 6) (ds4 : G.degree (s 4) = 6) :
    ∃ z, frame.Chart R z := by
  have t := align geo a b start
  let z : Fin 20 → W := ![x,r 2,r 6,r 0,r 1,s 4,s 3,s 2,x,x,x,x,x,x,x,x,x,r 3,r 4,r 5]
  have h : frame.Outline R ([0, 3] : List (Fin 8)) z := by
    constructor
    · intro c
      change Fin 8 at c
      fin_cases c
      exacts [dx,dr2,dr6,dr0,dr1,ds4,ds3,ds2]
    intro c hc
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl|rfl
    · intro i
      change Fin 7 at i
      fin_cases i
      exacts [a.order 6,a.order 5,a.order 4,a.order 3,a.order 2,a.order 1,a.order 0]
    · intro i
      change Fin 6 at i
      fin_cases i
      exacts [t.order 5,t.order 4,t.order 3,t.order 2,t.order 1,t.order 0]
  exact h.complete geo (rest := ([1, 2, 4, 5, 6, 7] : List (Fin 8))) (by decide +kernel)

end Wrap

end

end FourColor.Augment.Local.Straight.Surround.Toll
