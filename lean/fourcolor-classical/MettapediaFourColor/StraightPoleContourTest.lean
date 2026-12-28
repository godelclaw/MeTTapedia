import MettapediaFourColor.LocalPortContourBond
import MettapediaFourColor.StraightPoleBondSupply

/-!
# Replace an odd walk by conflicting edge requests in two rounds
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port.Height.Flood

attribute [local instance] Classical.propDecidable


open Port.Wheel Parallel Ternary

open Port Port.Dual Fin.NatCast
open Port.Wheel.Parallel.Ternary.ThreeFives

open ThreeFives.Diameter

open ThreeFives.Diameter.Barrier
open Moment.Chamber.Layer.Batch
open Crown (ink)

variable {d : G.Dart} {b : Fin 6 → W} {f : W → Ink}
local notation "H" => MultiArc.graph keep R d

open Moment.Chamber.Layer

def FreeBond (J : SimpleGraph W) (p : W → Ink) (b : Fin 6 → W) :=
  ∃ t i j u, Offered t i j ∧ Bond J (b i) (b j) u ∧ Barrier.Arc b u ∧
    ¬ Collision J p b u t

variable {J : SimpleGraph W}

theorem free_iff (disk : Contour.Integrates J)
    (ring : ∀ i, J.Adj (b i) (b (i + 1))) (inj : Function.Injective b)
    (ok : Vertex.Proper J f) : FreeBond J f b ↔ ArcPassage J f b := by
  constructor
  · rintro ⟨t,i,j,u,a,h,r,no⟩
    exact ⟨t,i,j,u,a,h,r,(clear_collision disk ring inj ok a.1).mpr no⟩
  rintro ⟨t,i,j,u,a,h,r,clear⟩
  exact ⟨t,i,j,u,a,h,r,(clear_collision disk ring inj ok a.1).mp clear⟩

variable [Finite W]
include geo in
theorem triangle_requests (disk : MultiDisks geo) (t : TriangleAt R d)
    (int : Contour.Integrates H) :
    ∃ b, TriangleRim R d b ∧
      ∀ p, Vertex.Proper H p → p ∘ b = w0 →
        (FreeBond H p b → OneReturn R d b p) ∧
        ∀ e : Ink, e ≠ 0 → ink 3 ≠ e →
          (Batch.Two G H p (ink 3) e ↔ FreeBond H p b) := by
  obtain ⟨z,r,solve⟩ := triangle_bond geo disk t
  refine ⟨z,r,fun p good home => ?_⟩
  rw [free_iff int r.ring r.distinct good]
  exact solve p good home

end
end FourColor.Augment.Local.Straight.Surround
