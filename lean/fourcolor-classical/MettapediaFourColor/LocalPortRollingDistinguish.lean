import MettapediaFourColor.LocalPortRollingEntrance

/-!
# Locating the incoming corner from the six incident weights
-/
namespace FourColor.Augment.Local.Port.Dual.Rolling
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts Moment
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

open Wheel.Parallel Wheel.Parallel.Plate
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap

variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite]
  {R : Data G} {S : W → Prop} {a b c d : W} {n : ℕ}

namespace Current

variable {i j k u v : W} {m : ℕ}

variable [Fintype W] [DecidableEq W] {P : (W → Ink) → Prop}
  (pass : Passed) (geo : WheelGeometricDomain.Data R) (plane : Plane R)
  (fail : Failure (erase G S) G P)
local notation "X" => Moment.count P G
include pass geo plane fail

/-- Two steps erase the ambiguity between the incoming edges.
The edge whose weight must be positive lies two steps behind. -/
theorem distinguish (path : Chain G S n i j a) (l : Turn G i j a b)
    (r : Turn G j a b c) (db : G.degree b = 6) (sb : S b) (pos : 0 < X j a) :
    0 < X a c ∧ X a c < X b c := by
  obtain ⟨step,_⟩ := forward pass geo plane fail path l
  obtain ⟨ac,bc⟩ := forward pass geo plane fail (path.more l db sb) r
  have nonneg : 0 ≤ X i j := Moment.nonneg
  have other : 0 ≤ X a b := Moment.nonneg
  omega

theorem least (path : Chain G S n a b c) (lt : X a c < X b c)
    (edge : G.Adj c u) (ne : u ≠ a) : X a c < X u c := by
  by_cases same : u = b
  · exact same.symm ▸ lt
  have bound := minimum pass geo plane fail path edge ne same
  rw [symmetric P G c u] at bound
  omega

theorem locate (path : Chain G S n a b c) (lt : X a c < X b c)
    (other : Chain G S m i j c) : a = i ∨ a = j := by
  by_contra! diff
  obtain ⟨_,ia,ib⟩ := other.adjacent
  have small := least pass geo plane fail path lt ia.symm diff.1.symm
  have small' := least pass geo plane fail path lt ib.symm diff.2.symm
  have bound := minimum pass geo plane fail other path.adjacent.2.1.symm diff.1 diff.2
  rw [symmetric P G c a] at bound
  omega

/-- At each incoming edge, the third vertex of the opposite
triangle has a larger weight than the remaining predecessor. -/
theorem compare_left (path : Chain G S n a b c) (e : G.Adj a u) (f : G.Adj c u)
    (ne : b ≠ u) : 2 * X u c = X a c + 2 * X b c := by
  obtain ⟨ab,ac,bc⟩ := path.adjacent
  have eq := eq_other geo ac ab bc.symm e f ne
  have h : 2 * X c (other G a c b) = X a c + 2 * X b c :=
    (on_path pass geo plane fail path).near
  rwa [← eq, symmetric P G c u] at h

theorem compare_right (path : Chain G S n a b c) (e : G.Adj b u) (f : G.Adj c u)
    (ne : a ≠ u) : 2 * X u c = 2 * X a c + X b c := by
  obtain ⟨ab,ac,bc⟩ := path.adjacent
  have eq := eq_other geo bc ab.symm ac.symm e f ne
  have h : 2 * X c (other G b c a) = 2 * X a c + X b c :=
    (on_path pass geo plane fail path).acrossC
  rwa [← eq, symmetric P G c u] at h

end Current

end
end FourColor.Augment.Local.Port.Dual.Rolling
