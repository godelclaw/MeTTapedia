import MettapediaFourColor.LocalPortDiameterArc
import MettapediaFourColor.StraightPoleTriangleVisits

/-!
# Separation and two full rounds on the actual punctured sphere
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

include geo in
theorem TriangleRim.direct_of_full [Finite W]
    (t : TriangleAt R d) (rim : TriangleRim R d b)
    (ok : Vertex.Proper G f) : Direct (f ∘ b) := by
  classical
  let _ := Fintype.ofFinite W
  refine ⟨f (places R d (1 : Index 0)),f (places R d (2 : Index 0)),f d.fst,
    ok (places_adj geo d (show G.degree d.fst = 0+5 from t.1) 1),
    ok (petal_adjacent R d _).symm,ok (petal_adjacent R d _),?_,?_,?_⟩
  · exact ⟨ok (rim.left 0 (by decide)),ok (rim.left 1 (by decide)),ok (rim.left 2 (by decide))⟩
  · exact ⟨ok (rim.right 2 (by decide)),ok (rim.right 3 (by decide)),ok (rim.right 4 (by decide))⟩
  exact ⟨ok (rim.centre 4 (by decide)),ok (rim.centre 5 (by decide)),ok (rim.centre 0 (by decide))⟩

def Restores (R : Data G) (d : G.Dart) (b : Fin 6 → W) :=
  ∀ q, Vertex.Proper (MultiArc.graph keep R d) q → Fills (q ∘ b) →
    ∃ t, Vertex.Proper G t ∧ ∀ x, ¬MultiArc.hidden keep R d x → t x = q x

def OneReturn (R : Data G) (d : G.Dart) (b : Fin 6 → W) (p : W → Ink) :=
  let J := MultiArc.graph keep R d
  ∃ q i r, Round J p q (ink 3) ∧ Vertex.Proper G r ∧
    ∀ x, ¬MultiArc.hidden keep R d x → r x = Vertex.flip J q (ink 1) (b i) x

omit [G.LocallyFinite] in
theorem single_return (rim : TriangleRim R d b) (restore : Restores R d b)
    (ok : Vertex.Proper H f) (home : f ∘ b = w0) (hit : Passage H f b) :
    OneReturn R d b f := by
  obtain ⟨q,i,s,win⟩ := single_finish rim.ring home ok rim.distinct hit
  have good : Vertex.Proper H (Vertex.flip H q (ink 1) (b i)) := Vertex.flip_proper s.last
  obtain ⟨t,c,same⟩ := restore _ good (ThreeFives.direct (fun i => good (rim.ring i)) win)
  exact ⟨q,i,t,s,c,same⟩

omit [G.LocallyFinite] in
/-- At the hidden sites the first round can be chosen to agree with
the required last bit. Only live edges constrain that round. -/
theorem one_two (h : OneReturn R d b f) {e : Ink} (nz : e ≠ 0) (diff : ink 3 ≠ e) :
    Moment.Chamber.Layer.Batch.Two G H f (ink 3) e := by
  obtain ⟨q,i,r,s,ok,same⟩ := h
  have one := show ink 1 ≠ 0 by decide +kernel
  have sep := s.separates one (show ink 3 ≠ ink 1 by decide +kernel)
  have last : Round H q (Vertex.flip H q (ink 1) (b i)) (ink 1) := Round.single s.last one
  have sub : H ≤ G := fun _ _ g => g.2.2
  refine (Moment.Chamber.Layer.Batch.two_iff sub s.start (by decide +kernel) nz diff).mpr
    ⟨_,?_,(Moment.Chamber.Layer.Batch.lift_bit one).mpr ⟨r,ok,fun _ => rfl⟩⟩
  intro x y g
  change bit (ink 1) (r x) ≠ bit (ink 1) (r y)
  rw [same _ g.1.1,same _ g.1.2.1,← last.fixed,← last.fixed]
  exact sep g

end
end FourColor.Augment.Local.Straight.Surround
