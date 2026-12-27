import MettapediaFourColor.LocalPortArcRestore
import MettapediaFourColor.StraightEraseFill

/-!
# Finish a divided opening with one exposed neighbour
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

open Port Port.Dual Port.Wheel RimWord
open Fin.NatCast
variable {n s k : ℕ} [NeZero k] [Finite W] {O : Layout n (s + 2)} {L : Layout n k}
  (a : Arc.Align O L) (geo : WheelGeometricDomain.Data R)
  (d : G.Dart) (degree : G.degree d.fst = n + 5)
  (profile : ∀ i : Index n, G.degree (petal R d (-i)) = L.width i + 4)

local notation "z" => L.z geo d degree profile a.order
local notation "H" => petal R d (-(Arc.last n))
local notation "b" => Arc.shrink (s := s) H z

theorem finish_arc (disk : Divides (Arc.graph G d.fst H) b)
    (win : ∀ w, RimWord.Proper w → Reaches (Arc.Ready O) w)
    {p : W → Ink} (ok : Vertex.Proper (Arc.graph G d.fst H) p) :
    ∃ q, Vertex.Route (Arc.graph G d.fst H) p q ∧ Vertex.Proper G q := by
  obtain ⟨q,r,h⟩ := win _ (Arc.proper a geo d degree profile ok) disk p ok rfl
  obtain ⟨field,keep⟩ := Arc.restore a geo d degree profile (Vertex.route_proper ok r) h
  let f := fun v => PhysicalKempeBoundary.palette (field v)
  have last : Vertex.Route (Arc.graph G d.fst H) q f :=
    fill_erased (G := G) (I := Arc.hidden G d.fst H) keep
  exact ⟨_,r.trans last,fun _ _ e eq => field.valid e (PhysicalKempeBoundary.palette.injective eq)⟩

end
end FourColor.Augment.Local.Straight.Surround
