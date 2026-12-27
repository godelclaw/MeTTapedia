import Mettapedia.Combinatorics.WitnessRigidity.MirrorPriceReserve

/-!
# Conflict cliques price all remaining signed directions
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.MirrorPrice
open Finset
open scoped Classical

variable {I X : Type*}

noncomputable section

namespace Split

variable {K : Type*} {C : Cube I X} (P : Split C K)

/-- Occupied cross cells prevent the diagonal entries from having a common label. -/
def conflict (S : Finset I) (r : I) (x y : X) :=
  ∃ d ∈ S, (x,C.turn r y) ∈ P.core d ∨ (y,C.turn r x) ∈ P.core d

theorem cross {r : I} {x y : X} {k : K} (l : x ∈ P.group r k) (t : y ∈ P.group r k) :
    (x,C.turn r y) ∈ P.core r := by
  refine (P.memCore r _).mpr ⟨mem_product.mpr ⟨(mem_filter.mp l).1,
    C.toEven r y (mem_filter.mp t).1⟩,k,l,?_⟩
  simpa only [C.inv] using t

theorem incompatible {S : Finset I} {r : I} {x y : X} {k : K}
    (hr : r ∉ S) (e : P.conflict S r x y)
    (l : x ∈ P.group r k) (t : y ∈ P.group r k) : False := by
  obtain ⟨d,hd,h⟩ := e
  have g : r ≠ d := fun v => hr (v ▸ hd)
  have no := disjoint_left.mp (P.apart r d g)
  rcases h with h|h
  · exact no (P.cross l t) h
  · exact no (P.cross t l) h

def clique (S : Finset I) (r : I) (b : Bool) (U : Finset X) :=
  (∀ x ∈ U, x ∈ C.odd ∧ C.bit r x = b) ∧
  ∀ x ∈ U, ∀ y ∈ U, x ≠ y → P.conflict S r x y

theorem needed [Fintype K] {S : Finset I} {r : I} {b : Bool} {U : Finset X}
    (hr : r ∉ S) (h : P.clique S r b U) : U.card ≤ P.num r b := by
  have sub : U ⊆ (P.live r b).biUnion (fun k => U ∩ P.group r k) := by
    intro x hx
    obtain ⟨l,t⟩ := h.1 x hx
    have e : x ∈ P.group r (P.edge r x l) := mem_filter.mpr ⟨l,P.hit _ _ _⟩
    exact mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,x,e,t⟩,mem_inter.mpr ⟨hx,e⟩⟩
  refine le_trans (card_le_card sub) (le_trans card_biUnion_le ?_)
  have g (k : K) (_ : k ∈ P.live r b) : (U ∩ P.group r k).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨a,l⟩ := mem_inter.mp hx
    obtain ⟨d,t⟩ := mem_inter.mp hy
    by_contra v
    exact P.incompatible hr (h.2 x a y d v) l t
  simpa [num] using sum_le_sum g

end Split

end

end Mettapedia.Combinatorics.WitnessRigidity.MirrorPrice
