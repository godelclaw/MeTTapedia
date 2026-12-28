import Mettapedia.Combinatorics.WitnessRigidity.GateBudgetMatching

/-!
# Positive projections retain the cost bound including savings on fixed inputs
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.GateBudget
open Finset InversionBatches SharedNot
open scoped Classical

variable {X Y Z : Type*}

noncomputable section

variable {S : Pool X} {P : Pool Y} {e : Y → X} {f : X → Bool} {g : Y → Bool}
    {k i n d L : ℕ}

def Projects (S : Pool X) (P : Pool Y) (e : Y → X) :=
  ∀ p ∈ S, p ∘ e ∈ start P

theorem Projects.inputs (h : Projects S P e) : pull e (start S) ⊆ start P := by
  intro v hv
  rcases mem_union.mp hv with hv|hv
  · obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
    by_cases h' : Varies (p ∘ e)
    · exact h _ (mem_raw hp h'.of_comp)
    exact mem_union_right _ (constant_iff.mp h')
  exact mem_union_right _ hv

theorem Projects.cost (h : Projects S P e) (he : f ∘ e = g)
    (hc : Cost S f i n) : ∃ a b, a ≤ i ∧ b ≤ n ∧ Cost P g a b := by
  obtain ⟨T,ht,ho⟩ := hc
  obtain ⟨a,b,ha,hb,hc',_⟩ := ht.transfer e
  obtain ⟨U,hu,hv⟩ := hc'.enlarge h.inputs
  exact ⟨a,b,ha,hb,U,hu,he ▸ hv (pull_wire e ho)⟩

/-- Duplicate inputs in the projection are allowed. The additional charge
uses only source wires fixed to constants, never identified wires. -/
theorem Projects.lower (h : Projects S P e) (he : f ∘ e = g)
    (hd : Essential S f d) (hg : Varies g)
    (hl : ∀ ⦃a b⦄, a ≤ k → Cost P g a b → L ≤ b)
    (hi : i ≤ k) (hc : Cost S f i n) :
    L + d ≤ n + (live e (start S)).card := by
  obtain ⟨a,b,ha,hb,hv⟩ := hc.restrict hd h.inputs le_rfl (he.symm ▸ hg)
  have hh := hl (ha.trans hi) (he ▸ hb)
  omega

theorem Projects.amplified (t : Rule) (A : Full Y) {e : Domain Y k → X}
    (h : Projects S (copies t A k).raw e) (he : f ∘ e = (copies t A k).out)
    (hl : ∀ ⦃j⦄, Cost A.raw A.out 0 j → L ≤ j)
    (hi : i ≤ k) (hc : Cost S f i n) :
    L + (copies t A k).width ≤ n + A.width := by
  obtain ⟨_,_,ha,hb,hc'⟩ := h.cost he hc
  exact (additive t A hl (ha.trans hi) hc').trans (Nat.add_le_add_right hb _)

end

end Mettapedia.Combinatorics.WitnessRigidity.GateBudget
