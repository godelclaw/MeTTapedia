import MettapediaFourColor.LocalPortExchangeDouble
import MettapediaFourColor.LocalPortExchangeStagger

/-!
# A prescribed edge defect in every unfillable class on the six sites
-/
namespace FourColor.Augment.Local.Port.Vertex.Exchange
open SimpleGraph Mettapedia.GraphTheory.FourColor Relation
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

namespace Star
open Port.Dual Dual.Moment Wheel Wheel.Parallel Plate
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open Fin.NatCast Height.Flood EvenWheelBoundaryReading
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

namespace Double
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {p q : W → Ink} {x y i j : W} {a b c : Ink}

open Crown (ink)

def sample : Fin 8 → Ink := ![ink 3,ink 3,0,ink 1,ink 2,0,ink 1,ink 2]

theorem possible {w : RimWord.Word 6} (ok : Chamber.Fill w) : disk.Possible w := by
  obtain ⟨u,v,n,h0,h1,h2,h3,k3,k4,k5,k0⟩ := ok
  let m := ![u,v,w 0,w 1,w 2,w 3,w 4,w 5]
  refine ⟨m,?_,?_⟩
  · intro j
    change Fin 6 at j
    fin_cases j <;> rfl
  intro c i
  change Fin 2 at c
  fin_cases c
  · change Fin 5 at i
    fin_cases i
    exacts [n,h3,h2,h1,h0]
  change Fin 5 at i
  fin_cases i
  exacts [k3,Ne.symm n,k0,k5,k4]

variable [Finite W] (geo : WheelGeometricDomain.Data R) {z : Fin 8 → W} (h : disk.Chart R z)
include geo h

theorem set_centres (u : q ∘ z ∘ disk.rim = doubleWord) :
    ∃ r, Vertex.Route (disk.chartGraph G z) q r ∧ r ∘ z = sample := by
  let r := fun i => if disk.support z i then ink 3 else q i
  have keep : ∀ i, ¬disk.support z i → r i = q i := fun _ no => ite_eq_right no
  have centre (c : Fin 2) : r (z (disk.base c)) = ink 3 :=
    ite_eq_left (show disk.support z _ from ⟨c,rfl⟩)
  have rim (j : Fin 6) : r (z (disk.rim j)) = doubleWord j :=
    (keep _ (h.outside geo room j)).trans (congrFun u j)
  refine ⟨r,Straight.Surround.fill_erased (G := G) (I := disk.support z) keep,?_⟩
  funext i
  fin_cases i
  exacts [centre 0,centre 1,rim 0,rim 1,rim 2,rim 3,rim 4,rim 5]

theorem prescribed (sep : Divides (disk.chartGraph G z) (z ∘ disk.rim))
    (ok : Vertex.Proper (disk.chartGraph G z) p) :
    (∃ q, Vertex.Route (disk.chartGraph G z) p q ∧ Vertex.Proper G q) ∨
    (∃ q, Vertex.Route (disk.chartGraph G z) p q ∧ q ∘ z = sample) := by
  by_cases win : ∃ q, Vertex.Route (disk.chartGraph G z) p q ∧ Chamber.Fill (q ∘ z ∘ disk.rim)
  · obtain ⟨q,r,k⟩ := win
    obtain ⟨t,c,e⟩ := h.restore geo room (Vertex.route_proper ok r) (possible k)
    exact .inl ⟨t,r.trans (Straight.Surround.fill_erased (G := G) (I := disk.support z) e),c⟩
  push Not at win
  obtain ⟨q,r,e⟩ := stagger sep ok (h.sides geo room) win
  obtain ⟨s,t,m⟩ := set_centres geo h e
  exact .inr ⟨s,r.trans t,m⟩

theorem fault (ok : Vertex.Proper (disk.chartGraph G z) p) (e : p ∘ z = sample) :
    Fault G p (ink 3) (z 0) (z 1) := by
  have value : ∀ i, p (z i) = sample i := congrFun e
  have mate {i j : W} (d : G.Adj i j) (t : p i = p j) (s : disk.support z i) :
      (i = z 0 ∧ j = z 1) ∨ (i = z 1 ∧ j = z 0) := by
    obtain ⟨c,rfl⟩ := s
    obtain ⟨k,rfl⟩ := h.cover geo d
    rw [value,value] at t
    have test : ∀ c : disk.Cell, ∀ k : Fin (disk.count c),
        sample (disk.base c) = sample (disk.tip c k) →
        (disk.base c = (0 : Fin 8) ∧ disk.tip c k = (1 : Fin 8)) ∨
        (disk.base c = (1 : Fin 8) ∧ disk.tip c k = (0 : Fin 8)) := by decide +kernel
    rcases test c k t with ⟨l,r⟩|⟨l,r⟩
    · exact .inl ⟨congrArg z l,congrArg z r⟩
    exact .inr ⟨congrArg z l,congrArg z r⟩
  refine ⟨value 0,value 1,?_⟩
  intro i j d k
  by_cases s : disk.support z i
  · exact mate d k s
  by_cases l : disk.support z j
  · rcases mate d.symm k.symm l with ⟨a,b⟩|⟨a,b⟩
    · exact .inr ⟨b,a⟩
    exact .inl ⟨b,a⟩
  exact (ok ⟨s,l,d⟩ k).elim

end Double

end Star

end
end FourColor.Augment.Local.Port.Vertex.Exchange
