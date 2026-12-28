import MettapediaFourColor.LocalPortDiameterVisits
import MettapediaFourColor.StraightPoleTriangleReturn

/-!
# Simultaneous diameter paths on a punctured sphere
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

def VisitsFrom (H : SimpleGraph W) (b : Fin 6 → W) (p : W → Ink) :=
  (∃ q, Home H b p q) ∧ ∀ q, Home H b p q → Diameter.Visits H b p q

variable [Finite W]

include geo in
theorem triangle_visits (disk : MultiDisks geo) (d : G.Dart) (h : TriangleAt R d) :
    ∃ b, TriangleRim R d b ∧
      let H := MultiArc.graph keep R d
      ∀ p, Vertex.Proper H p →
        (∃ q, Vertex.Route H p q ∧ Vertex.Proper G q) ∨ VisitsFrom H b p := by
  obtain ⟨b,rim,div,_,alt⟩ := triangle_disk_alternative geo d disk h
  exact ⟨b,rim,fun f ok => (alt f ok).imp_right (from_class div rim.ring ok)⟩

def JunctionSupply (R : Data G) :=
  ∀ ⦃p x y⦄, G.degree p = 5 → G.Adj p x → G.Adj p y → G.Adj x y →
    G.degree x = 5 → G.degree y = 5 →
    ∃ d b, AroundTriple R p x y d ∧ TriangleRim R d b ∧
      let H := MultiArc.graph keep R d
      (∃ f, Vertex.Proper H f) ∧
      ∀ f, Vertex.Proper H f → VisitsFrom H b f

include geo in
theorem junction_supply (disk : MultiDisks geo) (start : LowOpen G)
    (miss : ¬∃ f, Vertex.Proper G f) : JunctionSupply R := by
  intro p x y dp px py xy dx dy
  obtain ⟨d,h,t,e⟩ := triangle_dart geo dp px py xy dx dy
  obtain ⟨b,rim,alt⟩ := triangle_visits geo disk d t
  refine ⟨d,b,⟨h,t,e⟩,rim,triangle_opening d start t,fun f ok => (alt f ok).resolve_left ?_⟩
  rintro ⟨u,_,c⟩
  exact miss ⟨u,c⟩

def SupportsJunction (R : Data G) (p : W) :=
  ∃ d : G.Dart, ∃ b, d.fst = p ∧ TriangleAt R d ∧ TriangleRim R d b ∧
    ∃ f, Vertex.Proper (MultiArc.graph keep R d) f ∧ f ∘ b = w0 ∧
      Junction (MultiArc.graph keep R d) b f

omit [Finite W] in
theorem at_junction (sup : JunctionSupply R) (dp : G.degree p = 5)
    (h : LeafPay.Triangle G p) : SupportsJunction R p := by
  obtain ⟨x,y,px,py,xy,dx,dy⟩ := h
  obtain ⟨d,b,⟨v,t,_⟩,rim,⟨f,ok⟩,all⟩ := sup dp px py xy dx dy
  obtain ⟨⟨q,hq⟩,both⟩ := all f ok
  obtain ⟨_,⟨_,_,u,_,⟨r,w⟩,j⟩,_⟩ := both q hq
  exact ⟨d,b,v,t,rim,u,Vertex.route_proper ok r,w,j⟩

end
end FourColor.Augment.Local.Straight.Surround
