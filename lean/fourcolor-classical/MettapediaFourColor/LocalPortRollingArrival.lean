import MettapediaFourColor.LocalPortRollingWalk
import MettapediaFourColor.LocalPortRollingShort

/-!
# The exact patch at the terminating pentagon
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


def visited (geo : WheelGeometricDomain.Data R) (t : Flag G) (x : W) :=
  ∃ v, Walk geo t v ∧ (v.x = x ∨ v.y = x ∨ v.z = x)

variable {S : W → Prop}

inductive Tail (G : SimpleGraph W) [G.LocallyFinite] (S : W → Prop) : W → W → W → Prop
| first {a b c} (da : G.degree a = 5) (db : G.degree b = 5) (dc : G.degree c = 6)
    (sa : S a) (sb : S b) (sc : S c) : Tail G S a b c
| second {x a b c} (h : Turn G x a b c) (dx : G.degree x = 5)
    (da : G.degree a = 5) (db : G.degree b = 6) (dc : G.degree c = 6)
    (sx : S x) (sa : S a) (sb : S b) (sc : S c) : Tail G S a b c
| long {a b c n} (p : Chain G S n a b c) : Tail G S a b c

omit [Finite W] in
theorem Tail.extend {a b c d : W} (s : Tail G S a b c) (h : Turn G a b c d)
    (deg : G.degree d = 6) (inS : S d) : Tail G S b c d := by
  cases s with
  | first da db dc sa sb sc => exact .second h da db dc deg sa sb sc inS
  | second f dx da db dc sx sa sb sc =>
    exact .long (.begin f h dx da db dc deg sx sa sb sc inS)
  | long path => exact .long (.more path h deg inS)

theorem Walk.tail (path : Walk geo t u) (dx : G.degree t.x = 5) (dy : G.degree t.y = 5)
    (last : G.degree u.z = 6) : Tail G (visited geo t) u.x u.y u.z := by
  induction path with
  | nil =>
    exact .first dx dy last ⟨_, .nil, .inl rfl⟩ ⟨_, .nil, .inr (.inl rfl)⟩
      ⟨_, .nil, .inr (.inr rfl)⟩
  | next path six ih =>
    exact (ih six).extend (turn geo _) last ⟨_, .next path six, .inr (.inr rfl)⟩

theorem Tail.fill {a b c d : W} {p : W → Ink} (plane : Plane R) (pass : Tests)
    (tail : Tail G S a b c) (h : Turn G a b c d) (deg : G.degree d = 5) (sd : S d)
    (field : Defect G c d p) (geo : WheelGeometricDomain.Data R) :
    ∃ q, Vertex.Route (erase G S) p q ∧ Vertex.Proper G q := by
  have ok : Vertex.Proper (remove G ![a, b, c, d]) p :=
    field.outside ⟨2, rfl⟩ (fun _ _ => rfl)
  cases tail with
  | first da db dc sa sb sc =>
    refine short_repair geo plane one_ready (one_native geo h da db dc deg)
      pass.short (le_remove ?_) ok
    intro i
    change Fin 4 at i
    fin_cases i
    · exact sa
    · exact sb
    · exact sc
    · exact sd
  | @second x _ _ _ l dx da db dc sx sa sb sc =>
    refine short_repair geo plane two_ready (two_native geo l h dx da db dc deg)
      pass.second (le_remove ?_) (field.outside ⟨(3 : Fin 5), rfl⟩ (fun _ _ => rfl))
    intro i
    change Fin 5 at i
    fin_cases i
    · exact sx
    · exact sa
    · exact sb
    · exact sc
    · exact sd
  | long path => exact path.repair geo plane pass.period h deg sd ok

/-- An opening on the final edge suffices. The input field may
be prescribed arbitrarily, subject only to that single fault. -/
theorem Walk.repair {p : W → Ink} (path : Walk geo t u) (plane : Plane R)
    (pass : Tests) (dx : G.degree t.x = 5) (dy : G.degree t.y = 5)
    (dz : G.degree t.z ≠ 5) (last : G.degree u.z = 5) (field : Defect G u.y u.z p) :
    ∃ q, Vertex.Route (erase G (visited geo t)) p q ∧ Vertex.Proper G q := by
  rcases path.last with rfl | ⟨v, part, six, rfl⟩
  · exact (dz last).elim
  exact (part.tail dx dy six).fill plane pass (turn geo v) last
    ⟨_, path, .inr (.inr rfl)⟩ field geo

end Flag

end
end FourColor.Augment.Local.Port.Dual.Rolling
