import MettapediaFourColor.StraightPoleCentreMissing

/-!
# A cover by two closed neighbourhoods or four exceptions
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Fintype W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port.Height.Flood

attribute [local instance] Classical.propDecidable

variable {a b z t : W}

variable {c u : W}


open Port.Wheel Parallel Ternary

namespace Centre
def Region (G : SimpleGraph W) (s : Finset W) :=
  s.card ≤ 4 ∨ ∃ a : W, ∀ x ∈ s, a = x ∨ G.Adj a x

def TwoRegions (G : SimpleGraph W) [G.LocallyFinite] :=
  ∃ s t : Finset W, (∀ x ∈ LargeFaces G, x ∈ s ∨ x ∈ t) ∧ Region G s ∧ Region G t

omit [Fintype W] [G.LocallyFinite] in
theorem neighbourhood (a : W) (s : Finset W) (sub : ∀ x ∈ s, a = x ∨ G.Adj a x) :
    Region G s := .inr ⟨a,sub⟩

theorem two_stars (a b : W)
    (all : ∀ x ∈ LargeFaces G, (a = x ∨ G.Adj a x) ∨ (b = x ∨ G.Adj b x)) :
    TwoRegions G := by
  let s (v : W) := (LargeFaces G).filter fun x => v = x ∨ G.Adj v x
  refine ⟨s a,s b,?_,neighbourhood a _ (fun x m => (Finset.mem_filter.mp m).2),
    neighbourhood b _ (fun x m => (Finset.mem_filter.mp m).2)⟩
  exact fun x m => Or.imp (fun e => Finset.mem_filter.mpr ⟨m,e⟩)
    (fun e => Finset.mem_filter.mpr ⟨m,e⟩) (all x m)

theorem one_star (a : W) (few : (remote G a).card ≤ 4) : TwoRegions G := by
  let s := (LargeFaces G).filter fun x => a = x ∨ G.Adj a x
  refine ⟨s,remote G a,?_,neighbourhood a _ (fun x m => (Finset.mem_filter.mp m).2),.inl few⟩
  intro x m
  by_cases hit : a = x ∨ G.Adj a x
  · exact .inl (Finset.mem_filter.mpr ⟨m,hit⟩)
  exact .inr (Finset.mem_filter.mpr ⟨m,fun e => hit (.inl e.symm),fun e => hit (.inr e)⟩)

theorem remote_sub {a : W} {s t : Finset W}
    (all : ∀ x ∈ LargeFaces G, x ∈ s ∨ x ∈ t)
    (hit : ∀ x ∈ s, a = x ∨ G.Adj a x) : remote G a ⊆ t := by
  intro x m
  obtain ⟨big,miss,out⟩ := Finset.mem_filter.mp m
  exact (all x big).resolve_left fun e => (hit x e).elim miss.symm out

include geo in
theorem need_three (h : Guards R) (noTurn : ¬SoleTurn G)
    (many : 9 ≤ (LargeFaces G).card) : ¬TwoRegions G := by
  classical
  rintro ⟨s,t,all,ls,rt⟩
  rcases ls with left | ⟨a,ha⟩ <;> rcases rt with right | ⟨b,hb⟩
  · have sub : LargeFaces G ⊆ s ∪ t := fun x m => Finset.mem_union.mpr (all x m)
    have := (Finset.card_le_card sub).trans (Finset.card_union_le s t)
    omega
  · have := (outside_five geo h noTurn b).trans
      (Finset.card_le_card (remote_sub (fun x m => (all x m).symm) hb))
    omega
  · have := (outside_five geo h noTurn a).trans (Finset.card_le_card (remote_sub all ha))
    omega
  exact two_miss geo h noTurn a b (fun x m => Or.imp (ha x) (hb x) (all x m))


end Centre

end
end FourColor.Augment.Local.Straight.Surround
