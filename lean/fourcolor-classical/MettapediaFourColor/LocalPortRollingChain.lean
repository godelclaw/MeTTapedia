import MettapediaFourColor.LocalPortRollingRead
import MettapediaFourColor.LocalPortRollingCriteria

/-!
# Geometric repair at every length from one finite test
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
  {a b c d e : W}

variable {S : W → Prop} {n : ℕ} {p : W → Ink}

/-- Start with two adjacent pentagons and three successive hexagons.
Each further triangular face continues across the next edge.
The set S may be exactly the visited vertices. Repetitions at a
distance are allowed. The index counts hexagons beyond the first three. -/
inductive Chain (G : SimpleGraph W) [G.LocallyFinite] (S : W → Prop) :
    ℕ → W → W → W → Prop
| begin {x y a b c : W} (left : Turn G x y a b) (right : Turn G y a b c)
    (dx : G.degree x = 5) (dy : G.degree y = 5)
    (da : G.degree a = 6) (db : G.degree b = 6) (dc : G.degree c = 6)
    (sx : S x) (sy : S y) (sa : S a) (sb : S b) (sc : S c) : Chain G S 0 a b c
| more {a b c d : W} {i : ℕ} (prev : Chain G S i a b c)
    (step : Turn G a b c d) (dd : G.degree d = 6) (sd : S d) : Chain G S (i+1) b c d

omit [Finite W] in
theorem Chain.tail (path : Chain G S n a b c) :
    G.degree a = 6 ∧ G.degree b = 6 ∧ G.degree c = 6 ∧ S a ∧ S b ∧ S c := by
  induction path with
  | begin _ _ _ _ da db dc _ _ sa sb sc => exact ⟨da, db, dc, sa, sb, sc⟩
  | more _ _ dd sd ih =>
    obtain ⟨_, db, dc, _, sb, sc⟩ := ih
    exact ⟨db, dc, dd, sb, sc, sd⟩

theorem Chain.trace (geo : WheelGeometricDomain.Data R) (plane : Plane R)
    (path : Chain G S n a b c) :
    ribbon.Trace (erase G S) G n (window G ![a, b, c]) := by
  induction path with
  | begin l r dx dy da db dc sx sy sa sb sc =>
    apply read_seed geo plane (seed_native geo l r dx dy da db dc)
    apply le_remove
    intro i
    fin_cases i
    · exact sx
    · exact sy
    · exact sa
    · exact sb
    · exact sc
  | more prev step dd sd ih =>
    obtain ⟨da, db, dc, sa, sb, sc⟩ := prev.tail
    refine read_move geo plane (move_native geo step da db dc dd) (le_remove ?_) ih
    intro i
    fin_cases i
    · exact sa
    · exact sb
    · exact sc
    · exact sd

/-- Either a repetition of joint views or one invariant on counts
suffices. Both tests refer only to the same three finite charts. -/
def LongTest : Prop := PeriodFour ∨ ∃ I, ribbon.ByCounts I

theorem words_suffice {X : Set (Word 9)} (test : ribbon.ByWords X) :
    LongTest := .inr ⟨_,test.counts⟩

/-- Only the terminal four vertices have to be open in the input.
All intermediate recolourings restrict to one Kempe class outside S. -/
theorem Chain.restore (geo : WheelGeometricDomain.Data R) (plane : Plane R)
    (pass : LongTest) (path : Chain G S n a b c)
    (step : Turn G a b c d) (dd : G.degree d = 5) (sd : S d)
    (ok : Vertex.Proper (remove G ![a, b, c, d]) p) :
    ∃ q, Vertex.Route (erase G S) p q ∧ Vertex.Proper G q := by
  obtain ⟨da, db, dc, sa, sb, sc⟩ := path.tail
  have shared : erase G S ≤ remove G ![a, b, c, d] := by
    apply le_remove
    intro i
    fin_cases i
    · exact sa
    · exact sb
    · exact sc
    · exact sd
  obtain ⟨Z, last, eq⟩ := read_stop geo plane (stop_native geo step da db dc dd) shared
  rw [← eq] at ok
  rcases pass with loop | ⟨_,inv⟩
  · exact (path.trace geo plane).repair last loop ok
  exact (path.trace geo plane).repair_counts last inv ok

theorem Chain.repair (geo : WheelGeometricDomain.Data R) (plane : Plane R)
    (pass : PeriodFour) (path : Chain G S n a b c)
    (step : Turn G a b c d) (dd : G.degree d = 5) (sd : S d)
    (ok : Vertex.Proper (remove G ![a, b, c, d]) p) :
    ∃ q, Vertex.Route (erase G S) p q ∧ Vertex.Proper G q :=
  path.restore geo plane (.inl pass) step dd sd ok

end
end FourColor.Augment.Local.Port.Dual.Rolling
