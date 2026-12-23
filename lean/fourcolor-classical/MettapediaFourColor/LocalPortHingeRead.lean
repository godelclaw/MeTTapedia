import MettapediaFourColor.LocalPortHingeEscape
import MettapediaFourColor.LocalPortTripleGain

/-!
# An eight-centre repair from degrees and cyclic order

The first five specified spokes have degrees 5,5,5 at 0,1,2
and 5,5 at 4,5. One of the two remaining neighbours has
degree six and sees an exterior five on its side of the triple.
The other neighbour has unrestricted degree.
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

def patch (h : W) (J Y : Fin 7 → W) (i j : Fin 7) (w : W) :=
  w = h ∨ w = J i ∨ w = Y j ∨ ∃ k : Fin 7, (k.val < 3 ∨ k = 4 ∨ k = 5) ∧ w = J k

variable [Finite W] (atlas : Atlas R) (d : G.Dart) (deg : G.degree d.fst = 7)
  (disk : Divides (erase G (· = d.fst)) (outwards (petal (n := 2) R d)))
  (run : ∀ k : Fin 7, k.val < 3 ∨ k = 4 ∨ k = 5 → G.degree (petal (n := 2) R d k) = 5)
  (i j : Fin 7) (side : i = 3 ∧ j = 3 ∨ i = 6 ∧ j = 0)
  (six : G.degree (petal (n := 2) R d i) = 6)

include disk run side six

theorem read_relay :
    let U := petal (n := 2) R d
    let A := Fan.before (n := 2) atlas.geo d deg
    Relay R (patch d.fst U A i j) d.fst U A i j := by
  have first (k : Fin 7) (l : k.val < 3) := run k (.inl l)
  have f := read_row atlas.geo d deg first
  exact ⟨⟨f,read_order atlas.geo d deg,disk,.inl rfl,
    fun k l => .inr (.inr (.inr ⟨k,.inl l,rfl⟩))⟩,first,
    ⟨.inr (.inr (.inr ⟨4,by decide,rfl⟩)),run 4 (by decide)⟩,
    ⟨.inr (.inr (.inr ⟨5,by decide,rfl⟩)),run 5 (by decide)⟩,side,.inr (.inl rfl),six⟩

theorem relay_colour (seam : G.degree (Fan.before (n := 2) atlas.geo d deg j) = 5)
    (start : Defect G d.fst (petal (n := 2) R d 1) p) :
    ∃ q, Vertex.Route (erase G (patch d.fst (petal (n := 2) R d)
      (Fan.before (n := 2) atlas.geo d deg) i j)) p q ∧ Vertex.Proper G q :=
  (read_relay atlas d deg disk run i j side six).colour atlas ⟨.inr (.inr (.inl rfl)),seam⟩ start

end
end FourColor.Augment.Local.Port.Dual.Moment.Triple

namespace FourColor.Augment.Local.Port.Dual.Moment.Triple
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24OrbitFaceCyclicOrder GoertzelV24BridgelessFaceTwoSided
open GoertzelV24TwoDefectParity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
  {H : SimpleGraph (Face D)} (a : ReadsGraph D H) (g : Geometry G)
  (singles : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
  {S B : Face D → Prop} {e : H.Dart}

include sphere a g singles

theorem relay_gain [H.LocallyFinite] {R : Data H} (atlas : Atlas R)
    {h : Face D} {J Y : Fin 7 → Face D} {i j : Fin 7}
    (c : Relay R S h J Y i j) (t : Thin H S (Y j))
    {s : V → F2} {U : Finset V} (state : Narrow G s U) : ∃ v, Better G s v := by
  obtain ⟨_,start⟩ := entry_at sphere a g singles (dart (c.turn.row.wheel.spoke 1))
  obtain ⟨_,_,ok⟩ := c.colour atlas t start
  exact gain_of_tait g state (a.colour sphere g ok)

end
end FourColor.Augment.Local.Port.Dual.Moment.Triple
