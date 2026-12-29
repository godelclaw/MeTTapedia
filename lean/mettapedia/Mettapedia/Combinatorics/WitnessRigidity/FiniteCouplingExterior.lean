import Mettapedia.Combinatorics.WitnessRigidity.HybridCrossing
import Mettapedia.Combinatorics.WitnessRigidity.FiniteCouplingAssign

/-!
# Distinct external neighbors of a part in a locally sparse graph
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiniteCoupling
open Finset Real Concentration ReadProduct CrossRead SkipLaw SkipTrace SkipSparse SkipLoad
open scoped Classical BigOperators

noncomputable section

variable {I J C : Type*} [Fintype I] {G : I → I → Prop} {side : I → Bool}
variable {s n l : ℕ} {S T : Finset I} {i j : I} {paint : I × I → C}

def right (side : I → Bool) := univ.filter (fun i => side i = false)

theorem mem_right : i ∈ right side ↔ side i = false := by simp [right]

def outside (G : I → I → Prop) (S T : Finset I) := external (nb G) S T

theorem outside_le (hd : ∀ i, (nb G i).card ≤ 100) (S T : Finset I) :
    (outside G S T).card ≤ 100*S.card := by
  refine le_trans (card_le_card ?_) ((targets_le G S univ).trans (cap hd _ _))
  intro i hi
  obtain ⟨j,hj,hg⟩ := mem_biUnion.mp (mem_sdiff.mp hi).1
  exact mem_targets.mpr ⟨mem_univ _,j,hj,mem_nb.mp hg⟩

theorem from_right (hs : ∀ i j, G i j → G j i) (ha : Across G side)
    (hr : S ⊆ right side) (hu : S ⊆ T) :
    countTo G S univ ≤ (ConflictHybrid.inside G side (T ∪ outside G S T)).card := by
  apply card_le_card_of_injOn Prod.swap _ Prod.swap_injective.injOn
  intro p hp
  obtain ⟨hg,hi,_⟩ := mem_between.mp hp
  have he := mem_right.mp (hr hi)
  have hl : side p.2 = true := by
    have := ha _ _ hg
    cases hh : side p.2 <;> simp_all
  refine mem_filter.mpr ⟨ConflictHybrid.mem_forward.mpr ⟨hs _ _ hg,hl,he⟩,?_,
    mem_union_left _ (hu hi)⟩
  by_cases hh : p.2 ∈ T
  · exact mem_union_left _ hh
  exact mem_union_right _ (mem_sdiff.mpr ⟨mem_biUnion.mpr
    ⟨p.1,hi,mem_nb.mpr hg⟩,hh⟩)

theorem exterior (h : Host G side paint s) (hr : S ⊆ right side) (hu : S ⊆ T)
    (hc : T.card ≤ 100*s) :
    40000 * countTo G S univ ≤
      40000 * (outside G S T).card + 40002*T.card + 200*S.card := by
  have hh := from_right h.sym h.across hr hu
  have ht := outside_le h.degree S T
  have he := card_union_le T (outside G S T)
  have hs := card_le_card hu
  have hl := ConflictHybrid.internal_bound (S := T ∪ outside G S T)
    h.toSparse h.across (by omega)
  omega

theorem all_right (hs : ∀ i j, G i j → G j i) (ha : Across G side) :
    2 * countTo G (right side) univ = (arcs G).card := by
  have he : between G univ (right side) = ConflictHybrid.forward G side := by
    ext p
    rw [mem_between,ConflictHybrid.mem_forward,mem_right]
    constructor
    · rintro ⟨hg,_,hh⟩
      have := ha _ _ hg
      exact ⟨hg,by cases h : side p.1 <;> simp_all,hh⟩
    exact fun h => ⟨h.1,mem_univ _,h.2.2⟩
  rw [SkipSparse.reverse hs,countTo,he,ConflictHybrid.forward_card hs ha]

end

end Mettapedia.Combinatorics.WitnessRigidity.FiniteCoupling
