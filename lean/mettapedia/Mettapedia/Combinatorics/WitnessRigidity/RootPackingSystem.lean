import Mettapedia.Combinatorics.WitnessRigidity.FairCubeBlocks

/-!
# Rooted set systems with the extension property
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RootPacking
open Finset
open scoped Classical

variable {X I : Type*}

noncomputable section

/-- Each root has its own family of allowed sets. The extension axiom
is the one-point form of accessible union closure. -/
structure System (I X : Type*) where
  root : I → X
  inj : Function.Injective root
  ok : I → Finset X → Prop
  seed : ∀ i, ok i {root i}
  fixed : ∀ ⦃i S⦄, ok i S → root i ∈ S
  step : ∀ ⦃i S T⦄, ok i S → ok i T → ¬ T ⊆ S → ∃ x ∈ T, x ∉ S ∧ ok i (insert x S)

abbrev Parts (I X : Type*) := I → Finset X

variable {G : System I X} {i j : I} {S T : Finset X} {x : X} {k : ℕ}

theorem System.enlarge {S : Finset X} (hS : G.ok i S) (hT : G.ok i T)
    (h₁ : S.card ≤ k) (h₂ : k ≤ T.card) :
    ∃ U, G.ok i U ∧ S ⊆ U ∧ U ⊆ S ∪ T ∧ U.card = k := by
  rcases h₁.eq_or_lt with he|hl
  · exact ⟨S,hS,Subset.rfl,subset_union_left,he⟩
  obtain ⟨x,hx,hn,h⟩ := G.step hS hT (fun he => hl.not_ge (h₂.trans (card_le_card he)))
  have he := card_insert_of_notMem hn
  obtain ⟨U,hu,h₀,h₃,h₄⟩ := System.enlarge h hT (by omega : (insert x S).card ≤ k) h₂
  refine ⟨U,hu,(subset_insert _ _).trans h₀,h₃.trans ?_,h₄⟩
  exact union_subset (insert_subset (mem_union_right _ hx) subset_union_left) subset_union_right
termination_by k - S.card
decreasing_by omega

/-- A new point in a completion can be added after a feasible intermediate set. -/
theorem System.before {S : Finset X} (hS : G.ok i S) (hT : G.ok i T)
    (hs : S ⊆ T) (hx : x ∈ T) (hn : x ∉ S) :
    ∃ U, G.ok i U ∧ S ⊆ U ∧ U ⊆ T ∧ x ∉ U ∧ G.ok i (insert x U) := by
  obtain ⟨a,ha,ho,h⟩ := G.step hS hT (fun he => hn (he hx))
  by_cases he : a = x
  · subst a
    exact ⟨S,hS,Subset.rfl,hs,hn,h⟩
  have hh : x ∉ insert a S := by simp [Ne.symm he,hn]
  obtain ⟨U,hu,h₀,h₁,h₂,h₃⟩ := System.before h hT (insert_subset ha hs) hx hh
  exact ⟨U,hu,(subset_insert _ _).trans h₀,h₁,h₂,h₃⟩
termination_by T.card - S.card
decreasing_by
  have h₀ := card_le_card (insert_subset ha hs)
  have hc := card_insert_of_notMem ho
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.RootPacking
