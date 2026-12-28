import MettapediaFourColor.StraightBranchSpan

/-!
# The two exclusion diagrams at a branching triangle
-/
namespace FourColor.Augment.Local.Straight.Surround.Hinge.Branch
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open Port.Wheel.Parallel Port.Dual Port.Dual.Moment Port.Wheel.Parallel.Junction
open Plate EndCount LeafPay
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

variable {W : Type} [Fintype W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {p a b c d h g x y z u v t q w e i j k l : W}

def Repair (R : Data G) : Prop :=
  Found Fringe.frame R ∨ Found WideSpan.frame R

/-- The excluded disks have a geometric definition, independent of any colours. -/
structure Clear (R : Data G) : Prop where
  shape : Shape G
  still : Still R
  front : ¬ Repair R
  back : ¬ Repair (reflect R)

omit [Fintype W] in
theorem swap_bump (b : Bump G p q) : Bump G q p := by
  obtain ⟨z, pz, qz, dz⟩ := b
  exact ⟨z, qz, pz, dz⟩

end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
