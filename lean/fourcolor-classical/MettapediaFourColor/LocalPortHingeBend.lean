import MettapediaFourColor.LocalPortHingeTransmit

/-!
# Sending an opening beyond the rim of a seven

A six between the three fives and the opposite pair sees in
succession the outer seam, the last of the three, the hub and
the first of the opposite pair, or the reverse. Its opposite
sums turn the factor 9/4 into a factor at least 5/4 at the seam.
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

structure Bend (R : Data G) (u y x h v : W) : Prop where
  start : Corner R u x y
  middle : Corner R u h x
  stop : Corner R u v h

theorem Bend.read [Finite W] (b : Bend R u y x h v)
    (geo : WheelGeometricDomain.Data R) (six : G.degree u = 6) :
    ∃ r : Fin 6 → W, RimAt R u r ∧ r 0 = y ∧ r 1 = x ∧ r 2 = h ∧ r 3 = v := by
  obtain ⟨r,c,l,m⟩ := RimAt.start geo six b.start
  have two : r 2 = h := by
    have a : Corner R u (r 2) (r 1) := c.order 1
    rw [m] at a
    exact corner_left_unique a b.middle
  have three : r 3 = v := by
    have a : Corner R u (r 3) (r 2) := c.order 2
    rw [two] at a
    exact corner_left_unique a b.stop
  exact ⟨r,c,l,m,two,three⟩

namespace Turn

variable (f : Turn R S h J Y)
include f

theorem before (tri : Triangular R) : Bend R (J 3) (Y 3) (J 2) h (J 4) := by
  have c : Corner R (J 2) (Y 3) (J 3) := (f.row.rims 2 (by decide)).order 2
  have a : Corner R h (J 2) (J 3) := f.order.order 4
  have b : Corner R h (J 3) (J 4) := f.order.order 3
  exact ⟨Corner.rotate R tri (Corner.rotate R tri c),
    Corner.rotate R tri (Corner.rotate R tri a),Corner.rotate R tri b⟩

theorem after (tri : Triangular R) : Bend R (J 6) (J 5) h (J 0) (Y 0) := by
  have a : Corner R h (J 5) (J 6) := f.order.order 1
  have b : Corner R h (J 6) (J 0) := f.order.order 0
  have c : Corner R (J 0) (J 6) (Y 0) := (f.row.rims 0 (by decide)).order 4
  exact ⟨Corner.rotate R tri (Corner.rotate R tri a),
    Corner.rotate R tri b,Corner.rotate R tri c⟩

end Turn

variable [Fintype W] [DecidableEq W]

theorem Bend.upper (d : Blocked R S P) (su : S u) (six : G.degree u = 6)
    (b : Bend R u y x h v ∨ Bend R u v h x y) :
    count P G u v ≤ count P G u y + count P G u x := by
  rcases b with b|b
  · obtain ⟨r,c,rfl,rfl,rfl,rfl⟩ := b.read d.atlas.geo six
    have := d.balance su c
    have : 0 ≤ count P G u (r 4) := nonneg
    omega
  obtain ⟨r,c,rfl,rfl,rfl,rfl⟩ := b.read d.atlas.geo six
  have t : count P G u (r 2) + count P G u (r 3) =
      count P G u (r 5) + count P G u (r 0) := d.balance su (c.add 2)
  have : 0 ≤ count P G u (r 5) := nonneg
  omega

theorem Turn.outside (f : Turn R S h J Y) (d : Blocked R S P)
    (l : Thin G S (J 4)) (m : Thin G S (J 5))
    (i j : Fin 7) (side : i = 3 ∧ j = 3 ∨ i = 6 ∧ j = 0)
    (su : S (J i)) (six : G.degree (J i) = 6)
    (first : ∀ k : Fin 7, k.val < 3 → G.degree (J k) = 5) :
    5 * count P G h (J 1) ≤ 4 * count P G (J i) (Y j) := by
  have thin (k : Fin 7) (small : k.val < 3) : Thin G S (J k) :=
    ⟨f.run k small,first k small⟩
  have tri := d.atlas.geo.triangular
  rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have a := f.pair d l m 4 (.inl rfl) (u := J 3) (f.row.wheel.next 3)
    have b := Bend.upper d su six (.inl (f.before tri))
    have c : count P G (J 3) (J 2) ≤ count P G h (J 1) :=
      (same (thin 2 (by decide)) (thin 1 (by decide)) (f.row.wheel.next 1).symm
        (f.row.wheel.next 2).symm (f.row.wheel.spoke 1)).compare d
    omega
  have a := f.pair d l m 5 (.inr rfl) (u := J 6) (f.row.wheel.next 5).symm
  have b := Bend.upper d su six (.inr (f.after tri))
  have c : count P G (J 6) (J 0) ≤ count P G h (J 1) :=
    (same (thin 0 (by decide)) (thin 1 (by decide)) (f.row.wheel.next 0)
      (f.row.wheel.next 6) (f.row.wheel.spoke 1)).compare d
  omega

end
end FourColor.Augment.Local.Port.Dual.Moment.Triple
