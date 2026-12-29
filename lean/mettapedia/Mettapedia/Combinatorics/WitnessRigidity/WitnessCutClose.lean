import Mettapedia.Combinatorics.WitnessRigidity.WitnessCutCombine

/-!
# Each boundary message pays for a fresh set of home variables
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WitnessCut
open Finset CrossRead ProbeProjection Isolation SkipLaw SkipEdge SkipTrace SkipSparse SkipLoad PrefixFormula PrefixFormula.Form ProbeProjection.Rows
open scoped Classical

noncomputable section

variable {I Y K : Type*} {U B Z : Finset I} {x z : Bits I} {a b : Scheme Y I}
variable {r t s n : ℕ}

variable {p q : Panel I Y} {y : Finset I → Bits I} {w : Bits Y}


def Panel.close (p : Panel I Y) (a : Scheme Y I) (B U : Finset I) : Panel I Y where
  closed := U
  owner i := if i ∈ p.closed then p.owner i else U \ p.closed
  common := p.common ∪ (scope a ∩ B)
  tests := insert a p.tests
  count := p.count + 1

theorem Correct.close (h : Correct p a B U r t)
    (hu : Positioned a B U) (hn : Narrow r a B)
    (hl : t < (U \ p.closed).card) (ht : (U \ p.closed).card ≤ 2*t) :
    Correct (p.close a B U) a B U r t := by
  constructor
  · exact Subset.rfl
  · exact (inter_subset_inter hu.sub Subset.rfl).trans subset_union_right
  · exact union_subset h.copies subset_union_right
  · simp only [Panel.close,add_mul,one_mul]
    have hc : (scope a ∩ B).card ≤ r := by cases a <;> exact hn.1
    exact (card_union_le _ _).trans (Nat.add_le_add h.inputs hc)
  · exact (card_insert_le _ _).trans (Nat.add_le_add_right h.outputs _)
  · simp only [Panel.close,add_mul,one_mul]
    have := h.cost
    rw [card_sdiff_of_subset h.inside] at hl
    omega
  · intro i hi
    simp only [Panel.close] at hi ⊢
    split
    · next hx => exact h.small i hx
    · next hx => exact ⟨mem_sdiff.mpr ⟨hi,hx⟩,ht⟩
  intro y w he j z hz
  have hh : p.Agrees y w := he.sub subset_union_left (subset_insert _ _)
  apply Eq.trans (h.eval hh (U \ p.closed) z ?_)
  · exact (he _ _).2 a (mem_insert_self _ _)
  intro i hi
  rw [hz i hi]
  by_cases hc : i ∈ U
  · by_cases hx : i ∈ p.closed <;> simp [Panel.read,Panel.close,hc,hx]
  have hb := (mem_union.mp (hu.rest hi)).resolve_left hc
  have hx : i ∉ p.closed := fun h' => hc (h.inside h')
  simp only [Panel.read,Panel.close,ite_eq_right hc,ite_eq_right hx]
  exact (he _ _).1 i (mem_union_right _ (mem_inter.mpr ⟨hi,hb⟩))

def Divided (a : Scheme Y I) (B U : Finset I) (r t : ℕ) :=
  ∃ p, Correct p a B U r t ∧ (U \ p.closed).card ≤ t

theorem Correct.divide (h : Correct p a B U r t)
    (hu : Positioned a B U) (hn : Narrow r a B)
    (ht : (U \ p.closed).card ≤ 2*t) : Divided a B U r t := by
  by_cases hx : (U \ p.closed).card ≤ t
  · exact ⟨p,h,hx⟩
  exact ⟨_,h.close hu hn (lt_of_not_ge hx) ht,by simp [Panel.close]⟩

theorem divide_leaf (h : (scope a).card ≤ 1) (ht : 0 < t)
    (hu : Positioned a B U) : Divided a B U r t :=
  ⟨_,blank_correct a B U r t,
    (card_le_card sdiff_subset).trans ((card_le_card hu.sub).trans (h.trans ht))⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.WitnessCut
