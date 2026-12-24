import MettapediaFourColor.LocalPortRingFrame

/-!
# Following a six to a boundary

Start at any high vertex incident to a six. Collect all high
vertices reachable by free steps. An exit at one of these hubs
gives a geometric path. Otherwise the entire closed system can
be coloured using one smaller map.
-/
namespace FourColor.Augment.Local.Port.Ring
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Wheel
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

variable {V : Type} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite] {R : Data G}
  {H : V → Prop} {x y z u v : V}

def Route (G : SimpleGraph V) [G.LocallyFinite] (y z : V) :=
  Relation.ReflTransGen (Step G) y z

theorem Route.target (high : 7 ≤ G.degree y)
    (start : ∃ t, G.Adj y t ∧ G.degree t = 6) (p : Route G y z) :
    7 ≤ G.degree z ∧ ∃ t, G.Adj z t ∧ G.degree t = 6 := by
  induction p with
  | refl => exact ⟨high,start⟩
  | tail _ step _ =>
    obtain ⟨_,x,c,a⟩ := step
    exact ⟨a.high,x,a.second.symm,c.six⟩

theorem route_or_circuit (send : Budget.Delivery G) (high : 7 ≤ G.degree y)
    (start : ∃ t, G.Adj y t ∧ G.degree t = 6) :
    (∃ z, Route G y z ∧ Exit G z) ∨ Circuit G (Route G y) := by
  refine or_iff_not_imp_left.mpr fun no => ?_
  refine ⟨fun _ h => (Route.target high start h).1,fun _ h => (Route.target high start h).2,?_⟩
  intro u x h adj size
  have clear : Budget.Clear G u x := Classical.byContradiction fun ne => no ⟨u,h,x,adj,size,ne⟩
  have hu := (Route.target high start h).1
  obtain ⟨z,a⟩ := send hu clear
  exact ⟨clear,z,Relation.ReflTransGen.tail h ⟨hu,x,clear,a⟩,a⟩

theorem route_or_colour (geo : WheelGeometricDomain.Data R) (con : G.Connected)
    (law : Budget.SingleSide G) (send : Budget.Delivery G)
    (high : 7 ≤ G.degree y) (start : ∃ t, G.Adj y t ∧ G.degree t = 6)
    (small : Region.Supply G) :
    (∃ z, Route G y z ∧ Exit G z) ∨
      ∃ r, Vertex.Proper G r ∧ ∀ x, G.degree x = 6 → r x = 0 := by
  rcases route_or_circuit send high start with exit|f
  · exact .inl exit
  exact .inr (f.colour geo law con (show Route G y y from .refl) small)

end
end FourColor.Augment.Local.Port.Ring
