import MettapediaFourColor.LocalPortTripleSelect

/-!
# Opening counts across two consecutive sixes

At a six with two adjacent fives let T be the count on either spoke
to the fives. Let V be the next vertex on the rim and Z the count
two places beyond V. The spoke to V has count T + Z/2. When V is
a six the two spokes at V opposite the incoming triangle therefore
have combined count 2T + Z/2. The other end works in reverse order.

The extra opening Z is on a different edge. It can be absent from
the class of an opening at T. We keep its location in the conclusion.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Triple
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Triangle.Frame (write writes restore)
variable {W : Type} {G : SimpleGraph W} {p q : W → Ink} {x y u v s : W}
  {z : Fin 7 → W} {P : (W → Ink) → Prop}
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Wheel
variable {R : Data G} {h : W} {J Y : Fin 7 → W}
  {S : W → Prop} {r : Fin 6 → W} {e a b : G.Dart}
variable [G.LocallyFinite]

variable {t : Fin 6 → W} {i j k w : G.Dart}

/-- Read the two incoming vertices in either orientation at the second six. -/
structure Second (R : Data G) (S : W → Prop) (h x v : W) (t : Fin 6 → W) : Prop where
  row : RimAt R v t
  free : S v
  ends : (t 0 = h ∧ t 1 = x) ∨ (t 0 = x ∧ t 1 = h)

structure Adjacent (R : Data G) (S : W → Prop) (h : W) (r : Fin 6 → W) : Prop where
  row : RimAt R h r
  free : S h
  left : Thin G S (r 0)
  right : Thin G S (r 1)

namespace Adjacent
variable (f : Adjacent R S h r)
include f

theorem next [Finite W] (geo : WheelGeometricDomain.Data R) (sv : S (r 2))
    (deg : G.degree (r 2) = 6) : ∃ t, Second R S h (r 1) (r 2) t := by
  have a : Corner R h (r 2) (r 1) := f.row.order 1
  obtain ⟨t,c,d,e⟩ := RimAt.start geo deg (Corner.rotate R geo.triangular a)
  exact ⟨t,c,sv,.inl ⟨d,e⟩⟩

theorem prev [Finite W] (geo : WheelGeometricDomain.Data R) (sv : S (r 5))
    (deg : G.degree (r 5) = 6) : ∃ t, Second R S h (r 0) (r 5) t := by
  have a : Corner R h (r 0) (r 5) := f.row.order 5
  have b := Corner.rotate R geo.triangular (Corner.rotate R geo.triangular a)
  obtain ⟨t,c,d,e⟩ := RimAt.start geo deg b
  exact ⟨t,c,sv,.inr ⟨d,e⟩⟩

end Adjacent

section Count
variable [Fintype W] [DecidableEq W]

theorem Second.sum (m : Second R S h x v t) (d : Blocked R S P) :
    count P G h v + count P G x v = count P G v (t 3) + count P G v (t 4) := by
  have a := d.balance m.free m.row
  rw [symmetric _ _ h v,symmetric _ _ x v]
  rcases m.ends with ⟨l,r'⟩ | ⟨l,r'⟩ <;> rw [l,r'] at a <;> omega

theorem Adjacent.forward (f : Adjacent R S h r) (m : Second R S h (r 1) (r 2) t)
    (d : Blocked R S P) :
    4 * count P G h (r 1) + count P G h (r 4) =
    2 * (count P G (r 2) (t 3) + count P G (r 2) (t 4)) := by
  have a := (d.both f.row f.free f.left.free f.right.free f.left.degree f.right.degree).1
  have b := m.sum d
  have c := d.pentagon f.right.free f.right.degree (f.row.spoke 1).symm
    (f.row.edge d.atlas.geo.triangular 1)
  have e := same (R := R) f.left f.right (f.row.edge d.atlas.geo.triangular 0)
    (f.row.spoke 0) (f.row.spoke 1)
  have l : count P G h (r 0) ≤ count P G h (r 1) := e.compare d
  have u : count P G h (r 1) ≤ count P G h (r 0) :=
    (same f.right f.left (f.row.edge d.atlas.geo.triangular 0).symm
      (f.row.spoke 1) (f.row.spoke 0)).compare d
  change count P G (r 1) h = count P G (r 1) (r 2) at c
  rw [symmetric _ _ _ h] at c
  omega

theorem Adjacent.backward (f : Adjacent R S h r) (m : Second R S h (r 0) (r 5) t)
    (d : Blocked R S P) :
    4 * count P G h (r 0) + count P G h (r 3) =
    2 * (count P G (r 5) (t 3) + count P G (r 5) (t 4)) := by
  have a := (d.both f.row f.free f.left.free f.right.free f.left.degree f.right.degree).2
  have b := m.sum d
  have c := d.pentagon f.left.free f.left.degree (f.row.spoke 0).symm
    (f.row.edge d.atlas.geo.triangular 5).symm
  change count P G (r 0) h = count P G (r 0) (r 5) at c
  rw [symmetric _ _ _ h] at c
  omega

end Count
end
end FourColor.Augment.Local.Port.Dual.Moment.Triple
