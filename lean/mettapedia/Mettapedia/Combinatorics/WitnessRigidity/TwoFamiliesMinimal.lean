import Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesPromise

/-!
# Deleting the edges hit by one chosen member of a minimal transversal
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
open Finset Module
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}
variable {F : I → ℝ} {w : Fin (b+1) → J → ℝ} {f g : J → ℝ}

open PairGround PersistentProbe

structure Minimal (G : Finset (Finset I)) (T : Finset I) : Prop where
  cover : Cover G T
  least : ∀ X ⊆ T, Cover G X → T ⊆ X

def residual (G : Finset (Finset I)) (i : I) := G.filter (i ∉ ·)

theorem Minimal.empty (h : Minimal ∅ T) : T = ∅ :=
  Subset.antisymm (h.least ∅ (empty_subset _) (by simp [Cover])) (empty_subset _)

theorem Minimal.shrink (h : Minimal G T) (hi : i ∈ T) :
    Minimal (residual G i) (T.erase i) := by
  constructor
  · intro E he
    obtain ⟨he,hn⟩ := mem_filter.mp he
    obtain ⟨j,hj,hj'⟩ := h.cover _ he
    exact ⟨j,mem_erase.mpr ⟨fun h => hn (h ▸ hj'),hj⟩,hj'⟩
  intro X hx hc
  have hh : Cover G (insert i X) := by
    intro E he
    by_cases hn : i ∈ E
    · exact ⟨i,mem_insert_self ..,hn⟩
    obtain ⟨j,hj,hj'⟩ := hc E (mem_filter.mpr ⟨he,hn⟩)
    exact ⟨j,mem_insert_of_mem hj,hj'⟩
  have hu := h.least _ (insert_subset hi (hx.trans (erase_subset ..))) hh
  intro j hj
  obtain ⟨hn,hj⟩ := mem_erase.mp hj
  exact (mem_insert.mp (hu hj)).resolve_left hn

theorem on_edge (hm : ∀ T ∈ H, Minimal G T) (he : E ∈ G) (f : Finset I → ℕ) :
    ∑ T ∈ H, f T ≤ ∑ i ∈ E, ∑ T ∈ H.filter (i ∈ ·), f T := by
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro T ht
  obtain ⟨i,hi,hi'⟩ := (hm _ ht).cover _ he
  exact le_trans (by simp [hi]) (single_le_sum (f := fun j => if j ∈ T then f T else 0)
    (fun _ _ => Nat.zero_le _) hi')

theorem branch (H : Finset (Finset I)) (i : I) (a b : ℕ) :
    (∑ T ∈ H.filter (i ∈ ·), a^(b+1-T.card)) =
    ∑ X ∈ (H.filter (i ∈ ·)).image (·.erase i), a^(b-X.card) := by
  rw [sum_image]
  · refine sum_congr rfl fun T ht => ?_
    have hi := (mem_filter.mp ht).2
    have := card_pos.mpr (show T.Nonempty from ⟨i,hi⟩)
    rw [card_erase_of_mem hi,show b+1-T.card=b-(T.card-1) by omega]
  intro A ha B hb he
  change A.erase i = B.erase i at he
  exact (insert_erase (mem_filter.mp ha).2).symm.trans
    ((congrArg (insert i) he).trans (insert_erase (mem_filter.mp hb).2))

end

end Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
