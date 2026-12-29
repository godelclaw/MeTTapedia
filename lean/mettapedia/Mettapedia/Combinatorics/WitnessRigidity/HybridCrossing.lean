import Mettapedia.Combinatorics.WitnessRigidity.HybridOwners
import Mettapedia.Combinatorics.WitnessRigidity.SkipLoadSurplus
import Mettapedia.Combinatorics.WitnessRigidity.HybridForward

/-!
# Conflict opportunities across short components
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ConflictHybrid
open Finset CrossRead Real Concentration ReadProduct SkipLaw SkipTrace SkipSparse SkipLoad
open scoped Classical BigOperators

noncomputable section

variable {I X J : Type*} [Fintype I] {G : I → I → Prop} {side : I → Bool}
variable {i j : I} {S : Finset I} {F : Finset (I × I)} {s n r l : ℕ}

variable {E : Finset (Stream I)}

variable {C : Type*} {paint : I × I → C} {owner : I → J} [Fintype J]

def part (owner : I → J) (S : Finset I) (j : J) := S.filter fun i => owner i = j

def crossing (G : I → I → Prop) (side : I → Bool) (owner : I → J) (S : Finset I) :=
  forward G side \ univ.biUnion (fun j => inside G side (part owner S j))

theorem crossing_sub : crossing G side owner S ⊆ forward G side := sdiff_subset

theorem crossing_many (hg : Host G side paint s)
    (hu : ∀ j, (part owner S j).card ≤ 10101*s) :
    4898 * Fintype.card I ≤ 100 * (crossing G side owner S).card := by
  let L (j : J) := inside G side (part owner S j)
  have he := (card_eq_sum_card_fiberwise (s := S) (t := univ) (f := owner)
    (fun _ _ => mem_univ _))
  change S.card = ∑ j, (part owner S j).card at he
  have hh := sum_le_sum (s := univ) (fun j _ => internal_bound hg.toSparse hg.across (hu j))
  rw [← mul_sum,← mul_sum,← he] at hh
  have hc := (card_biUnion_le (s := univ) (t := L))
  have hl := card_le_univ S
  have hd := hg.dense
  have hf := forward_card hg.sym hg.across
  have hm : (forward G side).card ≤ (crossing G side owner S).card + (univ.biUnion L).card := by
    refine le_trans (card_le_card ?_) (card_union_le _ _)
    intro p hp
    by_cases h : p ∈ univ.biUnion L
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_sdiff.mpr ⟨hp,h⟩)
  unfold L at hc hm
  omega

theorem crossing_owner {p : I × I} (hp : p ∈ crossing G side owner S)
    (hl : p.1 ∈ S) (hr : p.2 ∈ S) : owner p.1 ≠ owner p.2 := by
  intro he
  exact (mem_sdiff.mp hp).2 (mem_biUnion.mpr ⟨owner p.2,mem_univ _,
    mem_filter.mpr ⟨crossing_sub hp,mem_filter.mpr ⟨hl,he⟩,mem_filter.mpr ⟨hr,rfl⟩⟩⟩)

theorem crossing_sep (G : I → I → Prop) (side : I → Bool) (owner : I → J) :
    Separated owner (crossing G side owner univ) :=
  fun _ hp => crossing_owner hp (mem_univ _) (mem_univ _)

end

end Mettapedia.Combinatorics.WitnessRigidity.ConflictHybrid
