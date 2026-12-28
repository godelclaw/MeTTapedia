import MettapediaFourColor.LocalPortPlateErased
import MettapediaFourColor.LocalPortPlateBack

/-!
# An oriented disk with one entrance and a repair for both orientations

The check on boundary words is independent of the ambient map. It may
use an arbitrary part of the punctured interior as its entrance. In
particular, the empty list accepts every proper exterior. The two
embeddings require only one proof of the exchange law.
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.Plate
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord Height.Flood
open SimpleGraphDartRotation
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

def Joined (P : Plate) : Prop :=
  ∀ i j : P.Cell, Relation.ReflTransGen (fun c d => P.AtCell c (P.base d)) i j

structure Contract (P : Plate) : Prop where
  room : P.Boundary
  joined : P.Joined
  mirrored : P.mirrors
  reverse : P.back.Boundary
  backward : P.back.Joined
  words : ∃ (c j : P.Cell) (entry exit : List (Pick P.k)),
    7 ≤ P.count c ∧ P.count j ≤ 6 ∧ P.AtCell c (P.base j) ∧
    P.Reads j entry ∧ P.Covers exit ∧
    ∀ w, Proper w → Pick.Fills entry w → Reaches (Pick.Fills exit) w

variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {P : Plate} {z : P.Label → W}

def Supplies (R : Data G) : Prop :=
  ∃ P : Plate, P.Contract ∧ ∃ z, P.Chart R z ∨ P.Chart (reflect R) z

theorem Contract.use [Finite W] (check : Contract P)
    (geo : WheelGeometricDomain.Data R) (h : Chart P R z)
    (disk : Divides (P.chartGraph G z) (z ∘ P.rim)) (erase : EraseLow G) :
    ∃ q f, Vertex.Proper (P.chartGraph G z) q ∧ Vertex.Route (P.chartGraph G z) q f ∧
      Vertex.Proper G f := by
  obtain ⟨c, _, _, _, high, low, link, read, cover, repair⟩ := check.words
  exact h.route_erased geo check.room disk erase c high low link read cover repair

end
end FourColor.Augment.Local.Port.Wheel.Parallel.Plate
