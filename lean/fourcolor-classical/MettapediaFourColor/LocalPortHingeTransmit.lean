import MettapediaFourColor.LocalPortHingeImage
import MettapediaFourColor.LocalPortTriplePathways

/-!
# A seven sends more than twice the input to an opposite pair

At a blocked seven with three consecutive fives, each of the two
exits admits offers on at most two thirds of its openings. This
strengthens the count on the common exterior even if arbitrary
other centres have been isolated as well.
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

abbrev outwards (J : Fin 7 → W) (i : Fin 7) := J (-i)

theorem read_order [Finite W] (geo : WheelGeometricDomain.Data R)
    (d : G.Dart) (deg : G.degree d.fst = 7) :
    RimAt R d.fst (outwards (petal (n := 2) R d)) := by
  constructor
  · intro j k e
    exact neg_injective (WheelNeighborhood.neighbor_injective R d geo.cyclic deg
      (by decide) e)
  · intro v adj
    obtain ⟨i,rfl⟩ := WheelNeighborhood.covers R d geo.cyclic deg adj
    exact ⟨-i,by simp [outwards,petal]⟩
  intro i
  have t := hub_corner (n := 2) R d geo.cyclic deg (-(i+1))
  rw [neg_add,add_assoc,neg_add_cancel,add_zero] at t
  rwa [outwards,outwards,neg_add]

structure Turn (R : Data G) (S : W → Prop) (h : W) (J Y : Fin 7 → W) : Prop where
  row : Rows R h J Y
  order : RimAt R h (outwards J)
  disk : Divides (erase G (· = h)) (outwards J)
  sh : S h
  run : ∀ i : Fin 7, i.val < 3 → S (J i)

namespace Turn

variable (f : Turn R S h J Y)
include f

omit [G.LocallyFinite] in
theorem left : Hinge.Sides R h (J 4) (J 3) (J 5) :=
  ⟨f.row.wheel.spoke 3,f.row.wheel.spoke 4,f.row.wheel.spoke 5,
    (f.row.wheel.next 3).symm,f.row.wheel.next 4,7,inferInstance,outwards J,
    2,f.order,f.disk,rfl,.inr ⟨rfl,rfl⟩⟩

omit [G.LocallyFinite] in
theorem right : Hinge.Sides R h (J 5) (J 6) (J 4) :=
  ⟨f.row.wheel.spoke 6,f.row.wheel.spoke 5,f.row.wheel.spoke 4,
    f.row.wheel.next 5,(f.row.wheel.next 4).symm,7,inferInstance,outwards J,
    1,f.order,f.disk,rfl,.inl ⟨rfl,rfl⟩⟩

variable [Fintype W] [DecidableEq W]

theorem amplify (d : Blocked R S P) :
    9 * count P G h (J 1) ≤ 2 * (count P G h (J 4) + count P G h (J 5)) := by
  have st : Stable (common G (J 2) (J 1) (J 0) h) P := by
    apply restrict d.stable
    rintro i ((rfl|rfl|rfl)|rfl)
    exacts [f.run 2 (by decide),f.run 1 (by decide),f.run 0 (by decide),f.sh]
  rw [symmetric _ _ h (J 1)]
  exact f.row.seven.strong st d.no (d.atlas.seven f.row) f.left f.right

theorem pair (d : Blocked R S P) (l : Thin G S (J 4)) (m : Thin G S (J 5))
    (i : Fin 7) (exit : i = 4 ∨ i = 5) (link : G.Adj u (J i)) :
    9 * count P G h (J 1) ≤ 4 * count P G u (J i) := by
  have g := f.amplify d
  have step (j) (rel : Relation.ReflTransGen (Passage R S) (J j) (J i))
      (t : Thin G S (J i)) : count P G h (J j) ≤ count P G u (J i) :=
    (route d.atlas.geo.triangular rel t (f.row.wheel.spoke j) link).compare d
  have a : Passage R S (J 4) (J 5) := .edge l m (f.row.wheel.next 4)
  have b : Passage R S (J 5) (J 4) := .edge m l (f.row.wheel.next 4).symm
  rcases exit with rfl|rfl
  · have := step 4 .refl l
    have := step 5 (.single b) l
    omega
  · have := step 4 (.single a) m
    have := step 5 .refl m
    omega

end Turn
end
end FourColor.Augment.Local.Port.Dual.Moment.Triple
