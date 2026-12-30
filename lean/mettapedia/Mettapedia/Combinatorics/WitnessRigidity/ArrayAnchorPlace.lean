import Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchorLevel

/-!
# Placing a family of repairs in specified slots
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchor
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade ArrayBand

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}

variable {h e v : ℕ}

variable {D E : Finset (Fin r)} {x y : Mask r l}

variable {f : ℕ}

variable {G H : Finset I} {z : I → ℕ}

variable {U₁ U₂ : Finset J} {F F' : J → Finset I} {ok : I → J → Prop}


structure Placed (V : Finset (Finset I)) (G : Finset I) (k : ℕ)
    (ok : I → J → Prop) (U : Finset J) (F : J → Finset I) : Prop where
  inside : ∀ x, ∀ i ∈ F x, i ∈ G ∧ ok i x ∧ x ∈ U
  cap : ∀ x, (F x).card ≤ k
  hit : ∀ i ∈ G, ∀ j, Deficit V i j → ∃ x, i ∈ F x ∧ j ∉ F x

theorem Placed.zero : Placed V ∅ k ok U₁ (fun _ => ∅) :=
  ⟨by simp,by simp,by simp⟩

theorem Placed.union [DecidableEq J] (h : Placed V G k ok U₁ F) (h' : Placed V H k ok U₂ F')
    (hd : Disjoint U₁ U₂) :
    Placed V (G ∪ H) k ok (U₁ ∪ U₂) (fun x => F x ∪ F' x) := by
  constructor
  · intro x i hi
    rcases mem_union.mp hi with hi|hi
    · obtain ⟨hi,hg,hm⟩ := h.inside _ _ hi
      exact ⟨mem_union_left _ hi,hg,mem_union_left _ hm⟩
    obtain ⟨hi,hg,hm⟩ := h'.inside _ _ hi
    exact ⟨mem_union_right _ hi,hg,mem_union_right _ hm⟩
  · intro x
    by_cases hx : x ∈ U₁
    · have he : F' x = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi =>
        disjoint_left.mp hd hx (h'.inside _ _ hi).2.2
      simpa [he] using h.cap x
    have he : F x = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi =>
      hx (h.inside _ _ hi).2.2
    simpa [he] using h'.cap x
  intro i hi j ht
  rcases mem_union.mp hi with hi|hi
  · obtain ⟨x,hx,hn⟩ := h.hit i hi j ht
    exact ⟨_,mem_union_left _ hx,fun hj => disjoint_left.mp hd
      (h.inside _ _ hx).2.2 (h'.inside _ _ ((mem_union.mp hj).resolve_left hn)).2.2⟩
  obtain ⟨x,hx,hn⟩ := h'.hit i hi j ht
  exact ⟨_,mem_union_right _ hx,fun hj => disjoint_left.mp hd.symm
    (h'.inside _ _ hx).2.2 (h.inside _ _ ((mem_union.mp hj).resolve_right hn)).2.2⟩

variable [Fintype J]

def load (F : J → Finset I) := ∑ x, (F x).card

theorem load_union (F F' : J → Finset I) :
    load (fun x => F x ∪ F' x) ≤ load F + load F' := by
  unfold load
  rw [← sum_add_distrib]
  exact sum_le_sum fun _ _ => card_union_le ..

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchor
