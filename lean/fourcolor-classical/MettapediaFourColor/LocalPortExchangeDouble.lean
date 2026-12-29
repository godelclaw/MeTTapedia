import MettapediaFourColor.LocalPortPlateShortFans
import MettapediaFourColor.LocalPortExchangeMinimum

/-!
# Reading two adjacent pentagons as one oriented six-site opening
-/
namespace FourColor.Augment.Local.Port.Vertex.Exchange
open SimpleGraph Mettapedia.GraphTheory.FourColor Relation
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

namespace Star
open Port.Dual Dual.Moment Wheel Wheel.Parallel Plate
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open Fin.NatCast Height.Flood EvenWheelBoundaryReading
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

namespace Double
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {p q : W → Ink} {x y i j : W} {a b c : Ink}

def disk : Plate where
  n := 2
  k := 6
  long := by decide
  row := ![[1,5,4,3,2],[5,0,2,7,6]]
  positive := by decide +kernel

theorem room : disk.Boundary := by decide +kernel

theorem joined : disk.Joined :=
  Junction.connectedVia disk (0 : Fin 2) (by decide +kernel)

theorem grows : disk.grows ([0] : List (Fin 2)) ([1] : List (Fin 2)) = true := by
  decide +kernel

variable [Finite W] (geo : WheelGeometricDomain.Data R)
include geo
theorem read (xy : G.Adj x y) (dx : G.degree x = 5) (dy : G.degree y = 5) :
    ∃ z, disk.Chart R z ∧ z (0 : Fin 8) = x ∧ z (1 : Fin 8) = y := by
  obtain ⟨r,o,r0⟩ := RimAt.around geo dx xy
  have d0 : G.degree (r 0) = 5 := r0.symm ▸ dy
  let z : Fin 8 → W := ![x,r 0,r 1,r 2,r 3,r 4,x,x]
  have init : disk.Outline R ([0] : List (Fin 2)) z := by
    constructor
    · intro c
      change Fin 2 at c
      fin_cases c
      exacts [dx,d0]
    intro c e i
    simp only [List.mem_singleton] at e
    subst c
    change Fin 5 at i
    fin_cases i
    exacts [o.order 4,o.order 3,o.order 2,o.order 1,o.order 0]
  have open1 := grows
  simp only [Plate.grows,Bool.and_eq_true,decide_eq_true_eq] at open1
  obtain ⟨w,t,g⟩ := init.extend geo open1.1
  have all : ∀ c : disk.Cell, c ∈ ((1 : Fin 2) :: [0]) := by decide +kernel
  exact ⟨w,⟨t.size,fun c => t.turn c (all c)⟩,
    g _ (.inl ⟨(0 : Fin 2),rfl⟩),(g _ (.inl ⟨(1 : Fin 2),rfl⟩)).trans r0⟩

variable {z : Fin 8 → W} (h : disk.Chart R z)
include h

theorem distinct : Function.Injective z := by
  intro i j e
  by_contra n
  exact h.short geo n ((by decide +kernel :
    ∀ x y : Fin 8, x ≠ y → disk.Short x y) i j n) e

end Double

end Star

end
end FourColor.Augment.Local.Port.Vertex.Exchange
