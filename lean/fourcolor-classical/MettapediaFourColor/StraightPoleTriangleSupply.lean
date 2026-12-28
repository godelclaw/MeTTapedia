import MettapediaFourColor.StraightPoleTriangleClass

/-!
# A complete repair unless the same field supplies all six edges
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Finite W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port.Height.Flood

attribute [local instance] Classical.propDecidable


open Port.Wheel Parallel Ternary

open Port Port.Dual Fin.NatCast
open Port.Wheel.Parallel.Ternary.ThreeFives

/-- The order on the two neighbours is fixed by the rotation. -/
def AroundTriple (R : Data G) (p x y : W) (d : G.Dart) :=
  d.fst = p ∧ TriangleAt R d ∧
  ((places R d (1 : Index 0) = x ∧ places R d (2 : Index 0) = y) ∨
   (places R d (1 : Index 0) = y ∧ places R d (2 : Index 0) = x))

def TriangleSupply (R : Data G) :=
  ∀ ⦃p x y⦄, G.degree p = 5 → G.Adj p x → G.Adj p y → G.Adj x y →
    G.degree x = 5 → G.degree y = 5 →
    ∃ d b, AroundTriple R p x y d ∧ TriangleRim R d b ∧
      let H := MultiArc.graph keep R d
      (∀ f, Vertex.Proper H f → FullClass H b f) ∧
      ∃ f, Vertex.Proper H f ∧ Network H f b

theorem network_supply (disk : MultiDisks geo) (start : LowOpen G)
    (miss : ¬∃ f, Vertex.Proper G f) : TriangleSupply R := by
  intro p x y dp px py xy dx dy
  obtain ⟨d,h,t,e⟩ := triangle_dart geo dp px py xy dx dy
  obtain ⟨b,rim,full⟩ := triangle_alternative geo d disk t
  have locked : ∀ f, Vertex.Proper (MultiArc.graph keep R d) f →
      FullClass (MultiArc.graph keep R d) b f :=
    fun f hf => (full f hf).resolve_left fun ⟨g,_,ok⟩ => miss ⟨g,ok⟩
  obtain ⟨f,ok⟩ := triangle_opening d start t
  obtain ⟨q,path,net⟩ := striped (locked f ok)
  exact ⟨d,b,⟨h,t,e⟩,rim,locked,q,Vertex.route_proper ok path,net⟩

/-- Count vertices with a geometric opportunity for the six edges.
Exteriors for different triangles need not have the same colouring. -/
def Supports (R : Data G) (p : W) :=
  ∃ d : G.Dart, ∃ b f, d.fst = p ∧ TriangleAt R d ∧ TriangleRim R d b ∧
    Vertex.Proper (MultiArc.graph keep R d) f ∧ Network (MultiArc.graph keep R d) f b

omit [Finite W] in
theorem supports_of_supply (sup : TriangleSupply R) (dp : G.degree p = 5)
    (h : LeafPay.Triangle G p) : Supports R p := by
  obtain ⟨x,y,px,py,xy,dx,dy⟩ := h
  obtain ⟨d,b,⟨v,t,_⟩,rim,_,f,ok,net⟩ := sup dp px py xy dx dy
  exact ⟨d,b,f,v,t,rim,ok,net⟩

end
end FourColor.Augment.Local.Straight.Surround
