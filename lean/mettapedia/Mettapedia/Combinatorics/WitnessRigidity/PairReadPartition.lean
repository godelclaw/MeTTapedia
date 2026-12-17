import Mettapedia.Combinatorics.WitnessRigidity.ObservationDegree

/-!
# A two-function form of the integral submodular partition argument

Treat each index as one unit. An integer allowance b can include
the contribution of previously assigned elements. If allocating i to
either side would break the inequalities, apply submodularity at
the two witnesses in opposite orders.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace PairRead

open Observation

variable {I : Type*} [DecidableEq I] {S : Finset I} {f g : Finset I → ℕ} {b : ℕ}

def Submodular (f : Finset I → ℕ) :=
  ∀ A B, f (A ∪ B) + f (A ∩ B) ≤ f A + f B

theorem Submodular.addIndex (h : Submodular f) (i : I) :
    Submodular (fun S => f (insert i S)) := by
  intro A B
  have t := h (insert i A) (insert i B)
  rwa [show insert i A ∪ insert i B = insert i (A ∪ B) by ext; simp,
    show insert i A ∩ insert i B = insert i (A ∩ B) by ext; simp; tauto] at t

theorem distribute {i : I} (hf : Submodular f) (hg : Submodular g) (hi : i ∉ S)
    (room : ∀ T ⊆ insert i S, #T+b ≤ f T + g T) :
    (∀ T ⊆ S, #T+(b+1) ≤ f (insert i T)+g T) ∨
    (∀ T ⊆ S, #T+(b+1) ≤ f T+g (insert i T)) := by
  by_contra! h
  obtain ⟨⟨A,u,hu⟩,B,v,hv⟩ := h
  have an : i ∉ A := fun m => hi (u m)
  have bn : i ∉ B := fun m => hi (v m)
  have low := room (A ∩ B) (inter_subset_left.trans (u.trans (subset_insert ..)))
  have high := room (insert i (A ∪ B)) (insert_subset_insert i (union_subset u v))
  rw [card_insert_of_notMem (by simp [an,bn])] at high
  have p := hf (insert i A) B
  have q := hg A (insert i B)
  rw [insert_union,insert_inter_of_notMem bn] at p
  rw [union_insert,inter_insert_of_notMem an] at q
  have := card_union_add_card_inter A B
  omega

theorem partition_score (hf : Submodular f) (hg : Submodular g)
    (room : ∀ T ⊆ S, #T+b ≤ f T + g T) :
    ∃ A B, A ∪ B = S ∧ Disjoint A B ∧ #S+b ≤ f A + g B := by
  induction S using Finset.induction_on generalizing f g b with
  | empty => exact ⟨∅,∅,by simp,by simp,room _ (Subset.refl _)⟩
  | @insert i S hi ih =>
    rcases distribute hf hg hi room with u|v
    · obtain ⟨A,B,e,d,k⟩ := ih (hf.addIndex i) hg u
      subst S
      simp only [mem_union,not_or] at hi
      refine ⟨insert i A,B,insert_union ..,disjoint_insert_left.mpr ⟨hi.2,d⟩,?_⟩
      rw [card_insert_of_notMem (by simp [hi])]
      omega
    obtain ⟨A,B,e,d,k⟩ := ih hf (hg.addIndex i) v
    subst S
    simp only [mem_union,not_or] at hi
    refine ⟨A,insert i B,union_insert ..,disjoint_insert_right.mpr ⟨hi.1,d⟩,?_⟩
    rw [card_insert_of_notMem (by simp [hi])]
    omega

end PairRead
end Mettapedia.Combinatorics.WitnessRigidity
