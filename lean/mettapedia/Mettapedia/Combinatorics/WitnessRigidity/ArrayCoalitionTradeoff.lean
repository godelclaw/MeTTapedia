import Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalitionGain

/-!
# The best possible bound on partial coverage from the observation and cover counts
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
open Finset
open scoped Classical

noncomputable section

variable {I J K : Type} {S A B : Finset I} {T U F : Finset J} {R : I → J → Prop}
variable {u n m b k d t w p r l s q a g : ℕ}


theorem Hits.upper (h : Hits A R T) (q t : ℕ) :
    remaining A R t ≤ max (q*optimum A R-q*t) (A.card-(q+1)*t) := by
  obtain ⟨B,hb,he⟩ := h.best
  obtain ⟨F,_,hF,hc⟩ := hb.trim q t
  rw [he] at hc
  exact (remaining_le A R hF).trans hc

theorem Hits.linear (h : Hits A R T) (ht : A.card-optimum A R ≤ t) :
    remaining A R t = optimum A R-t := by
  have hh := h.upper 1 t
  have := h.lower t
  omega

theorem Hits.zero (h : Hits A R T) (ht : optimum A R ≤ t) :
    remaining A R t = 0 := by
  obtain ⟨B,hb,he⟩ := h.best
  have hz : exposed A R B = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨hi,hh⟩ := mem_exposed.mp hi
    obtain ⟨j,hj,hij⟩ := hb _ hi
    exact hh _ hj hij
  have hc := remaining_le A R (he.le.trans ht)
  simpa [hz] using hc

def groups (T U : Finset J) (q : ℕ) := (T ×ˢ range q) ∪ (U ×ˢ {q})
def first (p : J × ℕ) (j : J) := p.1 = j

theorem group_card (T U : Finset J) (q : ℕ) :
    (groups T U q).card = q*T.card + U.card := by
  have hh : Disjoint (T ×ˢ range q) (U ×ˢ {q}) := by
    refine disjoint_left.mpr fun p hp hp' => ?_
    have he := mem_range.mp (mem_product.mp hp).2
    exact he.ne (mem_singleton.mp (mem_product.mp hp').2)
  rw [groups,card_union_of_disjoint hh,card_product,card_product]
  simp [mul_comm]

theorem group_hits (hs : U ⊆ T) (q : ℕ) : Hits (groups T U q) first T := by
  intro p hp
  refine ⟨p.1,?_,rfl⟩
  rcases mem_union.mp hp with h|h
  · exact (mem_product.mp h).1
  exact hs (mem_product.mp h).1

theorem group_optimum (hs : U ⊆ T) (hq : 0 < q) :
    optimum (groups T U q) first = T.card := by
  have hh := group_hits hs q
  refine le_antisymm hh.le ?_
  obtain ⟨B,hb,he⟩ := hh.best
  rw [← he]
  apply card_le_card
  intro i hi
  obtain ⟨j,hj,hij⟩ := hb (i,0) (mem_union_left _
    (mem_product.mpr ⟨hi,mem_range.mpr hq⟩))
  exact (show i = j from hij).symm ▸ hj

theorem exposure (T U F : Finset J) (q : ℕ) :
    exposed (groups T U q) first F = groups (T \ F) (U \ F) q := by
  ext ⟨i,a⟩
  simp only [mem_exposed,groups,mem_union,mem_product,first,mem_sdiff]
  grind

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
