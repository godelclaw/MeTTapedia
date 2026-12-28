import MettapediaFourColor.LocalPortThreeFivesRephase
import MettapediaFourColor.StraightPoleTriangleReturn

/-!
# Two simultaneous switch criteria on the embedded six sites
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

include geo in
/-- The order on the rim is supplied in the embedding. Reconstruct
from the one field produced by the batch and the final short exchange. -/
theorem triangle_rephase [Finite W] (disk : MultiDisks geo) (d : G.Dart) (h : TriangleAt R d) :
    ∃ b, TriangleRim R d b ∧
      let H := MultiArc.graph keep R d
      ∀ p, Vertex.Proper H p → p ∘ b = ThreeFives.stripe → RephaseTest H p b →
        ∃ c a q, a ≠ 0 ∧ Phase H p b a c ∧ q = ThreeFives.field p a c ∧
          Vertex.Route H p q ∧ Vertex.Proper H q ∧ q ∘ b = ThreeFives.stripe ∧ Finish R d q := by
  obtain ⟨b,rim,div,restore,_⟩ := triangle_disk_alternative geo d disk h
  refine ⟨b,rim,?_⟩
  intro H p ok start test
  obtain ⟨c,a,t,n,r,first,last,good,win⟩ := rephase_fill div ok start test
  exact ⟨c,a,_,n,r,rfl,first,Vertex.route_proper ok first,r.rim.trans start,t,last,good,
    restore _ good (ThreeFives.direct (fun i => good (rim.ring i)) win)⟩

variable [Fintype W] [DecidableEq W]

def Twice (H : SimpleGraph W) (S : Finset W) (b : Fin 6 → W) :=
  ∃ p q, Vertex.Proper H p ∧ Network H p b ∧ ThreeFives.Short H p q ∧
    Vertex.Proper H q ∧ Network H q b ∧ ¬ ThreeFives.Same S p q ∧
    Opposed H p b ∧ CutOff H p b ∧ Opposed H q b ∧ CutOff H q b

def PhaseSupply (R : Data G) :=
  RichSupply R ∧
  ∀ ⦃p x y⦄, G.degree p = 5 → G.Adj p x → G.Adj p y → G.Adj x y →
    G.degree x = 5 → G.degree y = 5 →
    ∃ d b, AroundTriple R p x y d ∧ TriangleRim R d b ∧
      let H := MultiArc.graph keep R d
      Twice H (triple R d)ᶜ b ∧
      ∀ f, Vertex.Proper H f → f ∘ b = ThreeFives.stripe → Opposed H f b ∧ CutOff H f b

theorem phases_of_rich (sup : RichSupply R) : PhaseSupply R := by
  refine ⟨sup,?_⟩
  intro p x y dp px py xy dx dy
  obtain ⟨d,b,t,rim,⟨f,g,ok,net,r,good,nextnet,diff⟩,full⟩ := sup dp px py xy dx dy
  let H := MultiArc.graph keep R d
  have every (u) (valid : Vertex.Proper H u) (eq : u ∘ b = ThreeFives.stripe) :
      Opposed H u b ∧ CutOff H u b :=
    ⟨(full u valid).1.opposed valid .refl eq,(full u valid).1.cutOff valid .refl eq⟩
  exact ⟨d,b,t,rim,⟨f,g,ok,net,r,good,nextnet,diff,(every f ok net.stripe_start).1,
    (every f ok net.stripe_start).2,every g good nextnet.stripe_start⟩,every⟩

def SupportsPhases (R : Data G) (p : W) :=
  ∃ d : G.Dart, ∃ b, d.fst = p ∧ TriangleAt R d ∧ TriangleRim R d b ∧
    Twice (MultiArc.graph keep R d) (triple R d)ᶜ b

theorem at_phases (sup : PhaseSupply R) (dp : G.degree p = 5)
    (h : LeafPay.Triangle G p) : SupportsPhases R p := by
  obtain ⟨x,y,px,py,xy,dx,dy⟩ := h
  obtain ⟨d,b,⟨v,t,_⟩,rim,two,_⟩ := sup.2 dp px py xy dx dy
  exact ⟨d,b,v,t,rim,two⟩

end
end FourColor.Augment.Local.Straight.Surround
