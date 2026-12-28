import Mettapedia.Combinatorics.WitnessRigidity.ExtensionQueriesLaw

/-!
# Recovering a set from the surviving labels of a block
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ExtensionQueries
open Finset
open scoped Classical

variable {V W : Type*} [DecidableEq V] [DecidableEq W] [Fintype V] [Fintype W]

noncomputable section

/-- Only the labels of elements outside the deleted set are visible. -/
structure Code (V W : Type*) where
  mark : Finset V → V → W
  address : Finset V → ℕ

structure Good (c : Code V W) (d : Finset V) (q : ℕ) : Prop where
  small : ∀ a ⊆ d, a.Nonempty → c.address a < q
  recover : ∀ a b z, a ⊆ d → b ⊆ d → a.Nonempty → b.Nonempty → z ⊆ a → z ⊆ b →
    c.address a = c.address b →
    (a \ z).image (c.mark a) = (b \ z).image (c.mark b) → a = b

omit [Fintype V] in
theorem encoder (d : Finset V) :
    ∃ e : Finset V → ℕ, (∀ a ⊆ d, e a < 2^d.card) ∧ Set.InjOn e ↑d.powerset := by
  let j := Fintype.equivFin ↥d.powerset
  let e (a : Finset V) := if h : a ∈ d.powerset then (j ⟨a,h⟩).val else 0
  refine ⟨e,fun a ha => ?_,?_⟩
  · rw [show e a = (j ⟨a,mem_powerset.mpr ha⟩).val from dite_eq_left _]
    simpa using (j ⟨a,mem_powerset.mpr ha⟩).isLt
  intro a ha b hb he
  rw [show e a = (j ⟨a,ha⟩).val from dite_eq_left _,show e b = (j ⟨b,hb⟩).val from dite_eq_left _] at he
  exact congrArg Subtype.val (j.injective (Fin.ext he))

variable {H : Finset V} {j : V → W}

/-- All elements beyond the block borrow a label already present there. -/
def paint (H : Finset V) (j : V → W) (a : Finset V) (x : V) :=
  if h : (a ∩ H).Nonempty ∧ x ∉ H then j h.1.choose else j x

omit [Fintype V] [Fintype W] [DecidableEq W] in
theorem paint_mem {a : Finset V} (ha : (a ∩ H).Nonempty) {x : V} (hx : x ∈ a) :
    ∃ y ∈ a ∩ H, j y = paint H j a x := by
  by_cases hh : x ∈ H
  · exact ⟨x,mem_inter.mpr ⟨hx,hh⟩,by simp [paint,hh]⟩
  rw [paint,dite_eq_left ⟨ha,hh⟩]
  exact ⟨_,ha.choose_spec,rfl⟩

omit [Fintype V] [Fintype W] in
theorem recover_block (hj : Set.InjOn j ↑H) {a b z : Finset V} (hb : (b ∩ H).Nonempty)
    (hz : z ⊆ b)
    (h : (a \ z).image (paint H j a) ⊆ (b \ z).image (paint H j b)) :
    a ∩ H ⊆ b := by
  intro x hx
  obtain ⟨ha,hh⟩ := mem_inter.mp hx
  by_cases hc : x ∈ z
  · exact hz hc
  obtain ⟨y,hy,he⟩ := mem_image.mp (h (mem_image_of_mem _ (mem_sdiff.mpr ⟨ha,hc⟩)))
  obtain ⟨v,hv,hv'⟩ := paint_mem (j := j) hb (mem_sdiff.mp hy).1
  have he' : j v = j x := hv'.trans (he.trans (by simp [paint,hh]))
  exact hj (mem_inter.mp hv).2 hh he' ▸ (mem_inter.mp hv).1

end

end Mettapedia.Combinatorics.WitnessRigidity.ExtensionQueries
