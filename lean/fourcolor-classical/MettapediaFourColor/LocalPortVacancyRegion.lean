import MettapediaFourColor.LocalPortVacancyDefect

/-!
# What a connected region can deliver from any exterior

The minimum is taken once. Each choice of a target is reached by a
continuation of that field in the original orbit. Different target
edges need not fail in the same final field.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Pentads
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap EvenWheelBoundaryReading
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {t s u : Finset W} {h x y : W} {p q r : W → Ink}

variable [G.LocallyFinite] [Finite W] [DecidableEq W]

theorem OneOutside.region (o : OneOutside G s) (low : Low G s)
    (conn : (G.induce (↑s : Set W)).Preconnected)
    (pent : ∃ v ∈ s, G.degree v = 5)
    (d : Triple.Atlas R) (ok : Vertex.Proper (erase G (· ∈ s)) p) :
    ∃ t q, Best G s p t q ∧ t.card ≤ 1 ∧
      ∀ a ∈ s, ∀ b ∈ s, G.Adj a b →
        (∃ u ⊆ ({a,b} : Finset W), ∃ r, Vertex.Route (erase G (· ∈ s)) q r ∧
          Best G s p u r) ∧
        (G.degree a = 5 → ∃ r, Vertex.Route (erase G (· ∈ s)) q r ∧
          Vertex.Proper (erase G (· ∈ ({b} : Finset W))) r) := by
  obtain ⟨x,mx,fx⟩ := pent
  obtain ⟨y,my,e⟩ := o.neighbour low mx
  have sp := o.supply low d.geo conn mx my e
  obtain ⟨t,q,c,k,edges,pins⟩ := sp.one low mx my e ⟨x,mx,fx⟩ d ok
  refine ⟨t,q,c,k,?_⟩
  intro a ma b mb ab
  have edge := o.all_edges low d.geo conn mx my e ma mb ab
  exact ⟨edges _ _ edge,pins _ _ edge⟩

def Active (G : SimpleGraph W) [G.LocallyFinite] (s : Finset W) (p : W → Ink) :=
  ∀ a ∈ s, G.degree a = 5 → ∀ b ∈ s, G.Adj a b →
    (G.degree b = 5 → ∀ y, G.Adj b y → Available G s p b y) ∧
    (G.degree b = 6 → ∀ y v, G.Adj b y → G.Adj b v → y ≠ v →
      Available G s p b y ∨ Available G s p b v)

theorem OneOutside.active (o : OneOutside G s) (low : Low G s)
    (conn : (G.induce (↑s : Set W)).Preconnected)
    (d : Triple.Atlas R) (ok : Vertex.Proper (erase G (· ∈ s)) p)
    (stop : ¬Finishes G s p) : Active G s p := by
  intro a ma fa b mb ab
  obtain ⟨t,q,best,_,h⟩ := o.region low conn ⟨a,ma,fa⟩ d ok
  obtain ⟨_,l,f⟩ := (h a ma b mb ab).2 fa
  exact openings_at d mb (best.reach.trans l) f stop

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads
