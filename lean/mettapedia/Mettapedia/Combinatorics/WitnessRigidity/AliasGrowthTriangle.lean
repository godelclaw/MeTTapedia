import Mettapedia.Combinatorics.WitnessRigidity.AliasGrowthChoice

/-!
# Counting codewords in a rectangle of a balanced cut
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AliasGrowth
open Finset CrossRead ResidualMemory
open scoped Classical

noncomputable section

variable {I J Q : Type*} [Fintype J] {k : ℕ} {x y z : Bits I}
variable {c : Bits I → Bits J} {U V : Finset J} {p q r : Bits J}

theorem differs {j : J} : j ∈ positions p q ↔ p j ≠ q j := by simp [positions]

theorem between (h : ∀ j, r j = p j ∨ r j = q j) :
    dist p r + dist r q = dist p q := by
  have hd : Disjoint (positions p r) (positions r q) := by
    refine disjoint_left.mpr ?_
    intro j hj hj'
    rcases h j with he|he
    · exact differs.mp hj he.symm
    · exact differs.mp hj' he
  have he : positions p r ∪ positions r q = positions p q := by
    ext j
    rw [mem_union,differs,differs,differs]
    rcases h j with eq|eq <;> simp [eq]
  rw [dist,dist,dist,← card_union_of_disjoint hd,he]

theorem Middle.rigid (h : Middle c k) (hm : ∀ j, c z j = c x j ∨ c z j = c y j) :
    z = x ∨ z = y := by
  by_contra! hne
  have h₁ := (h.2 _ _ hne.1.symm).1
  have h₂ := (h.2 _ _ hne.2).1
  have he := between hm
  by_cases hx : x = y
  · subst y
    have hh : dist (c x) (c x) = 0 := by simp [dist,positions]
    omega
  have h₃ := (h.2 _ _ hx).2
  omega

theorem three (hu : positions p q ⊆ U) (hv : positions p r ⊆ U) :
    dist p q + dist p r + dist q r ≤ 2*U.card := by
  let A := positions p q
  let B := positions p r
  have hd : Disjoint (A ∩ B) (positions q r) := by
    refine disjoint_left.mpr ?_
    intro j hj hj'
    obtain ⟨hne,hne'⟩ := mem_inter.mp hj
    have ha := differs.mp hne
    have hb := differs.mp hne'
    have hc := differs.mp hj'
    revert ha hb hc
    cases p j <;> cases q j <;> cases r j <;> decide
  have he : A ∩ B ∪ positions q r ⊆ U := by
    refine union_subset ((inter_subset_left).trans hu) ?_
    intro j hj
    by_cases h : p j = q j
    · exact hv (differs.mpr (h.symm ▸ differs.mp hj))
    exact hu (differs.mpr h)
  have hc := card_le_card he
  rw [card_union_of_disjoint hd] at hc
  have ht := card_le_card (union_subset hu hv)
  have hh := card_union_add_card_inter A B
  change A.card + B.card + (positions q r).card ≤ _
  change (A ∪ B).card ≤ _ at ht
  omega

theorem Middle.no_triple (h : Middle c k) (hu : U.card ≤ 3*k)
    (hx : x ≠ y) (hy : x ≠ z) (hz : y ≠ z)
    (ha : positions (c x) (c y) ⊆ U) (hb : positions (c x) (c z) ⊆ U) : False := by
  have h₁ := (h.2 x y hx).1
  have h₂ := (h.2 x z hy).1
  have h₃ := (h.2 y z hz).1
  have := three ha hb
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.AliasGrowth
