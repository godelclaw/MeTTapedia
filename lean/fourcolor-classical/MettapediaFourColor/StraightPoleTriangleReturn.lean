import MettapediaFourColor.StraightPoleTriangleExterior

/-!
# Two inequivalent fields with the same six terminals in each failing class
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Fintype W] [DecidableEq W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port.Height.Flood

attribute [local instance] Classical.propDecidable


open Port.Wheel Parallel Ternary

open Port Port.Dual Fin.NatCast
open Port.Wheel.Parallel.Ternary.ThreeFives

def TwoStripes (H : SimpleGraph W) (S : Finset W) (b : Fin 6 → W) :=
  ∃ p q, Vertex.Proper H p ∧ Network H p b ∧ ThreeFives.Short H p q ∧
    Vertex.Proper H q ∧ Network H q b ∧ ¬ ThreeFives.Same S p q

def RichSupply (R : Data G) :=
  ∀ ⦃p x y⦄, G.degree p = 5 → G.Adj p x → G.Adj p y → G.Adj x y →
    G.degree x = 5 → G.degree y = 5 →
    ∃ d b, AroundTriple R p x y d ∧ TriangleRim R d b ∧
      let H := MultiArc.graph keep R d
      TwoStripes H (triple R d)ᶜ b ∧
      ∀ f, Vertex.Proper H f → FullClass H b f ∧
        ∀ q, Vertex.Route H f q → q ∘ b = ThreeFives.stripe → Alternative H (triple R d)ᶜ q b

/-- The palette is fixed. Each step uses one entire component,
and every unchanged site retains its colour when the triangle is filled. -/
def Finish (R : Data G) (d : G.Dart) (q : W → Ink) :=
  let H := MultiArc.graph keep R d
  ∃ g, Few H q g ∧ Vertex.Proper H g ∧ ∃ t, Vertex.Proper G t ∧
    ∀ x, ¬MultiArc.hidden keep R d x → t x = g x

include geo in
theorem three_steps (d : G.Dart) (h : TriangleAt R d) (b : Fin 6 → W)
    (rim : TriangleRim R d b) (div : Divides (MultiArc.graph keep R d) b)
    (restore : ∀ q, Vertex.Proper (MultiArc.graph keep R d) q → Fills (q ∘ b) →
      ∃ t, Vertex.Proper G t ∧ ∀ x, ¬MultiArc.hidden keep R d x → t x = q x)
    (total : (∑ x, G.degree x) + 12 = 6 * Fintype.card W)
    (q : W → Ink) (ok : Vertex.Proper (MultiArc.graph keep R d) q)
    (eq : q ∘ b = ThreeFives.stripe) : Finish R d q ∨
      Alternative (MultiArc.graph keep R d) (triple R d)ᶜ q b := by
  apply or_iff_not_imp_left.mpr
  intro no
  have locked : ThreeFives.Watch (MultiArc.graph keep R d) q b := by
    refine ⟨div,eq,?_⟩
    intro g r
    have good := Vertex.route_proper ok r.route
    exact .inr fun win => no ⟨g,r,good,restore g good
      (ThreeFives.direct (fun i => good (rim.ring i)) win)⟩
  refine ThreeFives.alternative locked ok rim.ring ?_ (outside_sparse geo d h total)
  intro x y adj
  exact Finset.mem_compl.mpr fun m => adj.1 ((triple_hidden d x).mp m)

include geo in
/-- The graph supplies the order of the six sites and the restoration.
No hypothesis about failure of a colouring or of a Kempe class is used. -/
theorem triangle_play (disk : MultiDisks geo)
    (total : (∑ x, G.degree x) + 12 = 6 * Fintype.card W)
    (d : G.Dart) (h : TriangleAt R d) :
    ∃ b, TriangleRim R d b ∧ ∀ q, Vertex.Proper (MultiArc.graph keep R d) q →
      q ∘ b = ThreeFives.stripe → Finish R d q ∨
        Alternative (MultiArc.graph keep R d) (triple R d)ᶜ q b := by
  obtain ⟨b,rim,div,restore,_⟩ := triangle_disk_alternative geo d disk h
  exact ⟨b,rim,three_steps geo d h b rim div restore total⟩

include geo in
theorem rich_supply (disk : MultiDisks geo) (start : LowOpen G)
    (miss : ¬∃ f, Vertex.Proper G f)
    (total : (∑ x, G.degree x) + 12 = 6 * Fintype.card W) : RichSupply R := by
  intro p x y dp px py xy dx dy
  obtain ⟨d,h,t,e⟩ := triangle_dart geo dp px py xy dx dy
  obtain ⟨b,rim,div,restore,full⟩ := triangle_disk_alternative geo d disk t
  let H := MultiArc.graph keep R d
  have locked (f) (ok : Vertex.Proper H f) : FullClass H b f :=
    (full f ok).resolve_left fun ⟨g,_,good⟩ => miss ⟨g,good⟩
  have alt (f) (ok : Vertex.Proper H f) (q) (r : Vertex.Route H f q)
      (eq : q ∘ b = ThreeFives.stripe) : Alternative H (triple R d)ᶜ q b := by
    have test := three_steps geo d t b rim div restore total q (Vertex.route_proper ok r) eq
    refine test.resolve_left ?_
    rintro ⟨_,_,_,g,good,_⟩
    exact miss ⟨g,good⟩
  refine ⟨d,b,⟨h,t,e⟩,rim,?_,fun f ok => ⟨locked f ok,alt f ok⟩⟩
  obtain ⟨f,ok⟩ := triangle_opening d start t
  obtain ⟨q,r,net⟩ := ThreeFives.striped (locked f ok)
  obtain ⟨u,walk,eq,diff⟩ := alt f ok q r net.stripe_start
  have endPath := r.trans walk.route
  exact ⟨q,u,Vertex.route_proper ok r,net,walk,Vertex.route_proper ok endPath,
    (locked f ok).at_stripe _ endPath eq,diff⟩

def SupportsTwo (R : Data G) (p : W) :=
  ∃ d : G.Dart, ∃ b, d.fst = p ∧ TriangleAt R d ∧ TriangleRim R d b ∧
    TwoStripes (MultiArc.graph keep R d) (triple R d)ᶜ b

theorem two_of_rich (sup : RichSupply R) (dp : G.degree p = 5)
    (h : LeafPay.Triangle G p) : SupportsTwo R p := by
  obtain ⟨x,y,px,py,xy,dx,dy⟩ := h
  obtain ⟨d,b,⟨v,t,_⟩,rim,two,_⟩ := sup dp px py xy dx dy
  exact ⟨d,b,v,t,rim,two⟩

end
end FourColor.Augment.Local.Straight.Surround
