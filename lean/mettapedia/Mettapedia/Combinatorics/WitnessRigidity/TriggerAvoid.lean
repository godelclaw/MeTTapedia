import Mettapedia.Combinatorics.WitnessRigidity.TriggerParts

/-!
# The unique-disjointness count on a selected subset of sites
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger
open Finset CrossRead
open scoped Classical

noncomputable section

variable {I : Type} {S T : Finset I} {i j : I} {x y : I → Option Bool}
variable {X : Finset (I → Option Bool)} {b : Bool}

theorem Avoid.reduce (hv : Avoid (insert i T) X) (hi : i ∉ T) (b : Bool) :
    Avoid T (piece X i b) := by
  intro u hu v hV j hj hu' hV'
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hV
  have hn : j ≠ i := ne_of_mem_of_not_mem hj hi
  rw [drop_eq hn] at hu' hV'
  obtain ⟨k,hk,h₁,h₂⟩ := hv _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1
    j (mem_insert_of_mem hj) hu' hV'
  have he : k ≠ i := by
    rintro rfl
    have := neutral hx (by simp [h₁])
    have := neutral hy (by simp [h₂])
    grind
  exact ⟨k,hk,(drop_eq he).trans h₁,(drop_eq he).trans h₂⟩

theorem Lives.reduce (hl : Lives S X) (i : I) (b : Bool) : Lives (S.erase i) (piece X i b) := by
  intro y hy j hj
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  by_cases hn : j = i
  · simp [hn,drop]
  rw [drop_eq hn]
  exact hl _ (mem_filter.mp hx).1 _ fun h => hj (mem_erase.mpr ⟨hn,h⟩)

theorem Lives.bound (hl : Lives S X) : X.card ≤ 3^S.card := by
  let f : X → (S → Option Bool) := fun x i => x.val i.val
  have hf : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    funext j
    by_cases hj : j ∈ S
    · exact congrFun he ⟨j,hj⟩
    exact (hl _ x.property j hj).trans (hl _ y.property j hj).symm
  simpa using Fintype.card_le_of_injective f hf

/-- Kaibel and Weltge's bound, with forbidden single intersections only
at sites of T. The remaining free sites pay a factor of three each. -/
theorem Avoid.bound (hv : Avoid T X) (hl : Lives S X) (ht : T ⊆ S) :
    X.card ≤ 2^T.card * 3^(S.card - T.card) := by
  induction T using Finset.induction_on generalizing S X with
  | empty => simpa using hl.bound
  | @insert i T hi ih =>
    have h₁ := ht (mem_insert_self _ _)
    have h₂ : T ⊆ S.erase i := subset_erase.mpr ⟨(subset_insert _ _).trans ht,hi⟩
    have hb (b) := ih (hv.reduce hi b) (hl.reduce i b) h₂
    apply hv.cover.trans
    have hu := add_le_add (hb true) (hb false)
    rw [card_erase_of_mem h₁, Nat.sub_sub, add_comm 1] at hu
    rw [card_insert_of_notMem hi,pow_succ,mul_comm (2^T.card),mul_assoc,two_mul]
    exact hu

theorem Avoid.total [Fintype I] (hv : Avoid T X) :
    X.card * 3^T.card ≤ 2^T.card * 3^Fintype.card I := by
  have h := hv.bound (S := univ) (fun _ _ _ hn => (hn (mem_univ _)).elim) (subset_univ _)
  apply (Nat.mul_le_mul_right _ h).trans
  rw [card_univ,mul_assoc,← pow_add,Nat.sub_add_cancel (card_le_univ _)]

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger
