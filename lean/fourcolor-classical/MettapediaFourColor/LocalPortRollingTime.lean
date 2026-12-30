import MettapediaFourColor.LocalPortRollingPacked

/-!
# The length of every walk up to its first non-hexagon
-/
namespace FourColor.Augment.Local.Port.Dual.Rolling
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts Moment
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

open Wheel.Parallel Wheel.Parallel.Plate
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap

variable {W : Type} [Finite W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {geo : WheelGeometricDomain.Data R} {t u v : Flag G}

open Current
namespace Flag

def atTime (geo : WheelGeometricDomain.Data R) (t : Flag G) (i : ℕ) :=
  (step geo)^[i] t

theorem at_succ (geo : WheelGeometricDomain.Data R) (t : Flag G) (i : ℕ) :
    atTime geo t (i+1) = step geo (atTime geo t i) :=
  Function.iterate_succ_apply' _ _ _

theorem Walk.time (p : Walk geo t u) : ∃ n, atTime geo t n = u := by
  induction p with
  | nil => exact ⟨0,rfl⟩
  | next _ _ ih =>
    obtain ⟨i,rfl⟩ := ih
    exact ⟨i+1,at_succ geo t i⟩

theorem stops (geo : WheelGeometricDomain.Data R) (t : Starts G) :
    ∃ n, G.degree (atTime geo t.val n).z ≠ 6 := by
  obtain ⟨_,path,stop⟩ := reaches geo (t := t.val) (by rw [t.property.2.1]; decide)
  obtain ⟨i,rfl⟩ := path.time
  exact ⟨i,stop⟩

/-- The number of successive hexagons can be zero. -/
def length (geo : WheelGeometricDomain.Data R) (t : Starts G) :=
  Nat.find (stops geo t)

theorem stopped (geo : WheelGeometricDomain.Data R) (t : Starts G) :
    G.degree (atTime geo t.val (length geo t)).z ≠ 6 :=
  Nat.find_spec (stops geo t)

variable {s w : Starts G} {n i j : ℕ}

theorem before (lt : i < length geo s) : G.degree (atTime geo s.val i).z = 6 :=
  Classical.byContradiction fun no => lt.not_ge (Nat.find_min' (stops geo s) no)

theorem travel (le : i ≤ length geo s) : Walk geo s.val (atTime geo s.val i) := by
  induction i with
  | zero => exact .nil
  | succ i ih =>
    rw [at_succ]
    exact .next (ih (by omega)) (before le)

/-- The launch and time are both determined by a reached flag. -/
theorem time_injective (hi : i ≤ length geo s) (hj : j ≤ length geo w)
    (e : atTime geo s.val i = atTime geo w.val j) : s = w ∧ i = j := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => exact ⟨Subtype.ext e,rfl⟩
    | succ j =>
      have bad : G.degree (atTime geo s.val 0).y = 5 := s.property.2.1
      rw [e,at_succ] at bad
      have no : G.degree (atTime geo w.val j).z = 5 := bad
      have six := before hj
      omega
  | succ i ih =>
    cases j with
    | zero =>
      have bad : G.degree (atTime geo w.val 0).y = 5 := w.property.2.1
      rw [← e,at_succ] at bad
      have no : G.degree (atTime geo s.val i).z = 5 := bad
      have six := before hi
      omega
    | succ j =>
      rw [at_succ,at_succ] at e
      obtain ⟨a,b⟩ := ih (by omega) (by omega) (inj geo e)
      exact ⟨a,congrArg Nat.succ b⟩

end Flag

end
end FourColor.Augment.Local.Port.Dual.Rolling
