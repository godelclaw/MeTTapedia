import MettapediaFourColor.LocalPortRollingFlag

/-!
# An exit from a run of hexagons and its unique starting direction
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

namespace Flag


/-- Each continuation is compulsory until the first non-hexagon. -/
inductive Walk (geo : WheelGeometricDomain.Data R) (t : Flag G) : Flag G → Prop
| nil : Walk geo t t
| next {u : Flag G} (path : Walk geo t u) (six : G.degree u.z = 6) :
    Walk geo t (step geo u)

/-- In a finite graph a path with no possible incoming continuation
must eventually stop. Otherwise the step acts as a permutation on
the reached directions and supplies a predecessor of the start. -/
theorem reaches (geo : WheelGeometricDomain.Data R) (start : G.degree t.y ≠ 6) :
    ∃ u, Walk geo t u ∧ G.degree u.z ≠ 6 := by
  by_contra! no
  let A := {u // Walk geo t u}
  let f : A → A := fun u => ⟨step geo u.val, .next u.property (no _ u.property)⟩
  have one : Function.Injective f :=
    fun _ _ e => Subtype.ext (inj geo (congrArg Subtype.val e))
  obtain ⟨u, h⟩ := Finite.surjective_of_injective one ⟨t, .nil⟩
  have same : step geo u.val = t := congrArg Subtype.val h
  apply start
  rw [← same]
  exact no u.val u.property

theorem Walk.last (path : Walk geo t u) :
    u = t ∨ ∃ v, Walk geo t v ∧ G.degree v.z = 6 ∧ step geo v = u := by
  cases path with
  | nil => exact .inl rfl
  | next p s => exact .inr ⟨_, p, s, rfl⟩

theorem Walk.origin (path : Walk geo t u) (start : G.degree t.y ≠ 6)
    (other : Walk geo v u) (base : G.degree v.y ≠ 6) : t = v := by
  induction path with
  | nil =>
    rcases other.last with rfl | ⟨w, _, n, rfl⟩
    · rfl
    exact (start n).elim
  | next p six ih =>
    rcases other.last with e | ⟨w, q, _, h⟩
    · exact (base (e ▸ six)).elim
    exact ih ((inj geo h) ▸ q)

def exit (geo : WheelGeometricDomain.Data R) (t : Flag G) (start : G.degree t.y ≠ 6) :=
  (reaches geo start).choose

theorem exit_injective (geo : WheelGeometricDomain.Data R)
    {a : G.degree t.y ≠ 6} {b : G.degree v.y ≠ 6}
    (h : exit geo t a = exit geo v b) : t = v := by
  have q : Walk geo v (exit geo t a) := h.symm ▸ (reaches geo b).choose_spec.1
  exact (reaches geo a).choose_spec.1.origin a q b

end Flag

end
end FourColor.Augment.Local.Port.Dual.Rolling
