import Mettapedia.Combinatorics.WitnessRigidity.WitnessCutPanel

/-!
# Composing regions despite overlapping subtree supports
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WitnessCut
open Finset CrossRead ProbeProjection Isolation SkipLaw SkipEdge SkipTrace SkipSparse SkipLoad PrefixFormula PrefixFormula.Form ProbeProjection.Rows
open scoped Classical

noncomputable section

variable {I Y K : Type*} {U B Z : Finset I} {x z : Bits I} {a b : Scheme Y I}
variable {r t s n : ℕ}

variable {p q : Panel I Y} {y : Finset I → Bits I} {w : Bits Y}


variable {V : Finset I} {c : Scheme Y I}

def Panel.combine (p q : Panel I Y) : Panel I Y where
  closed := p.closed ∪ q.closed
  owner i := if i ∈ p.closed then p.owner i else q.owner i
  common := p.common ∪ q.common
  tests := p.tests ∪ q.tests
  count := p.count + q.count

theorem Panel.Agrees.sub (h : p.Agrees y w)
    (hc : q.common ⊆ p.common) (ht : q.tests ⊆ p.tests) : q.Agrees y w :=
  fun j k => ⟨((h j k).1).sub hc,fun a ha => (h j k).2 a (ht ha)⟩

theorem Panel.combine_read (p q : Panel I Y) (y : Finset I → Bits I)
    (j : Finset I) (i : I) :
    (p.combine q).read y j i =
      if i ∈ p.closed then y (p.owner i) i else q.read y j i := by
  by_cases h : i ∈ p.closed <;> simp [read,combine,h]

theorem Correct.combine (hp : Correct p a (B ∪ scope b) U r t)
    (hq : Correct q b (B ∪ scope a) V r t)
    (hd : Disjoint U V) (hu : U ∪ V = Z)
    (hc : c.uses = a.uses ++ b.uses) {op : Bool → Bool → Bool}
    (ho : ∀ x w, evalAt c x w = op (evalAt a x w) (evalAt b x w)) :
    Correct (p.combine q) c B Z r t := by
  have hh := hd.mono hp.inside hq.inside
  constructor
  · rw [← hu]
    exact union_subset_union hp.inside hq.inside
  · intro i hi
    obtain ⟨hi,hB⟩ := mem_inter.mp hi
    rcases mem_union.mp hi with hl|hr
    · exact mem_union_left _ (hp.shared (mem_inter.mpr ⟨hl,mem_union_left _ hB⟩))
    exact mem_union_right _ (hq.shared (mem_inter.mpr ⟨hr,mem_union_left _ hB⟩))
  · obtain ⟨hl,hr⟩ := copy_split (B := B) hc
    exact union_subset (hp.copies.trans hl) (hq.copies.trans hr)
  · simp only [Panel.combine,add_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add hp.inputs hq.inputs)
  · exact (card_union_le _ _).trans (Nat.add_le_add hp.outputs hq.outputs)
  · simp only [Panel.combine,add_mul,card_union_of_disjoint hh]
    exact Nat.add_le_add hp.cost hq.cost
  · intro i hi
    simp only [Panel.combine] at hi ⊢
    split
    · next h => exact hp.small i h
    · next h => exact hq.small i ((mem_union.mp hi).resolve_left h)
  intro y w h j z hz
  have hl : p.Agrees y w := h.sub subset_union_left subset_union_left
  have hr : q.Agrees y w := h.sub subset_union_right subset_union_right
  have hs : scope c = scope a ∪ scope b := by simp [scope,hc]
  rw [hs] at hz
  rw [ho,ho]
  apply congrArg₂ op
  · apply hp.eval hl j
    intro i hi
    rw [hz i (mem_union_left _ hi),Panel.combine_read,
      hq.cross hr (mem_union_right _ hi)]
    rfl
  · apply hq.eval hr j
    intro i hi
    rw [hz i (mem_union_right _ hi),Panel.combine_read]
    split
    · next hx =>
        have he := hp.cross hl (mem_union_right _ hi) j
        rw [Panel.read,ite_eq_left hx] at he
        rw [he,Panel.read,ite_eq_right (disjoint_left.mp hh hx)]
    exact rfl

end

end Mettapedia.Combinatorics.WitnessRigidity.WitnessCut
