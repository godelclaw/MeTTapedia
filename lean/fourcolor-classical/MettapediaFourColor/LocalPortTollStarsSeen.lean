import MettapediaFourColor.LocalPortTollGrow
import MettapediaFourColor.LocalPortTollRead
import MettapediaFourColor.LocalPortTollInnerFive
import MettapediaFourColor.LocalPortTollInnerSix
import MettapediaFourColor.LocalPortTollFarFive
import MettapediaFourColor.LocalPortTollFarSix

/-!
# The degrees along a single seven determine the disk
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
  {x : W} {r : Fin 7 → W}

namespace InnerFive

set_option maxHeartbeats 2400000 in
-- Normalise the rows and check their order of extension.
theorem supply (geo : WheelGeometricDomain.Data R) (a : RimAt R x r)
    (dx : G.degree x = 7) (dr0 : G.degree (r 0) = 5)
    (dr1 : G.degree (r 1) = 6) (dr2 : G.degree (r 2) = 5)
    (dr3 : G.degree (r 3) = 6) (dr4 : G.degree (r 4) = 5) :
    ∃ z, frame.Chart R z := by
  let z : Fin 16 → W := ![x,r 0,r 2,r 4,r 1,r 3,x,x,x,x,x,x,x,x,r 5,r 6]
  have h : frame.Outline R ([0] : List (Fin 6)) z := by
    constructor
    · intro c
      change Fin 6 at c
      fin_cases c
      exacts [dx,dr0,dr2,dr4,dr1,dr3]
    intro c hc
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    subst c
    · intro i
      change Fin 7 at i
      fin_cases i
      exacts [a.order 6,a.order 5,a.order 4,a.order 3,a.order 2,a.order 1,a.order 0]
  exact h.complete geo (rest := ([1, 2, 3, 4, 5] : List (Fin 6))) (by decide +kernel)

end InnerFive

namespace InnerSix

set_option maxHeartbeats 2400000 in
-- Normalise the rows and check their order of extension.
theorem supply (geo : WheelGeometricDomain.Data R) (a : RimAt R x r)
    (dx : G.degree x = 7) (dr0 : G.degree (r 0) = 5)
    (dr1 : G.degree (r 1) = 6) (dr2 : G.degree (r 2) = 6)
    (dr3 : G.degree (r 3) = 6) (dr4 : G.degree (r 4) = 5) :
    ∃ z, frame.Chart R z := by
  let z : Fin 17 → W := ![x,r 0,r 4,r 1,r 2,r 3,x,x,x,x,x,x,x,x,x,r 5,r 6]
  have h : frame.Outline R ([0] : List (Fin 6)) z := by
    constructor
    · intro c
      change Fin 6 at c
      fin_cases c
      exacts [dx,dr0,dr4,dr1,dr2,dr3]
    intro c hc
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    subst c
    · intro i
      change Fin 7 at i
      fin_cases i
      exacts [a.order 6,a.order 5,a.order 4,a.order 3,a.order 2,a.order 1,a.order 0]
  exact h.complete geo (rest := ([1, 2, 3, 4, 5] : List (Fin 6))) (by decide +kernel)

end InnerSix

namespace FarFive

set_option maxHeartbeats 2400000 in
-- Normalise the rows and check their order of extension.
theorem supply (geo : WheelGeometricDomain.Data R) (a : RimAt R x r)
    (dx : G.degree x = 7) (dr0 : G.degree (r 0) = 5)
    (dr1 : G.degree (r 1) = 6) (dr2 : G.degree (r 2) = 5)
    (dr3 : G.degree (r 3) = 6) (dr4 : G.degree (r 4) = 6)
    (dr5 : G.degree (r 5) = 5) :
    ∃ z, frame.Chart R z := by
  let z : Fin 18 → W := ![x,r 0,r 2,r 5,r 1,r 3,r 4,x,x,x,x,x,x,x,x,x,x,r 6]
  have h : frame.Outline R ([0] : List (Fin 7)) z := by
    constructor
    · intro c
      change Fin 7 at c
      fin_cases c
      exacts [dx,dr0,dr2,dr5,dr1,dr3,dr4]
    intro c hc
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    subst c
    · intro i
      change Fin 7 at i
      fin_cases i
      exacts [a.order 6,a.order 5,a.order 4,a.order 3,a.order 2,a.order 1,a.order 0]
  exact h.complete geo (rest := ([1, 2, 3, 4, 5, 6] : List (Fin 7))) (by decide +kernel)

end FarFive

namespace FarSix

set_option maxHeartbeats 2400000 in
-- Normalise the rows and check their order of extension.
theorem supply (geo : WheelGeometricDomain.Data R) (a : RimAt R x r)
    (dx : G.degree x = 7) (dr0 : G.degree (r 0) = 5)
    (dr1 : G.degree (r 1) = 6) (dr2 : G.degree (r 2) = 6)
    (dr3 : G.degree (r 3) = 6) (dr4 : G.degree (r 4) = 6)
    (dr5 : G.degree (r 5) = 5) :
    ∃ z, frame.Chart R z := by
  let z : Fin 19 → W := ![x,r 0,r 5,r 1,r 2,r 3,r 4,x,x,x,x,x,x,x,x,x,x,x,r 6]
  have h : frame.Outline R ([0] : List (Fin 7)) z := by
    constructor
    · intro c
      change Fin 7 at c
      fin_cases c
      exacts [dx,dr0,dr5,dr1,dr2,dr3,dr4]
    intro c hc
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    subst c
    · intro i
      change Fin 7 at i
      fin_cases i
      exacts [a.order 6,a.order 5,a.order 4,a.order 3,a.order 2,a.order 1,a.order 0]
  exact h.complete geo (rest := ([1, 2, 3, 4, 5, 6] : List (Fin 7))) (by decide +kernel)

end FarSix

end

end FourColor.Augment.Local.Straight.Surround.Toll
