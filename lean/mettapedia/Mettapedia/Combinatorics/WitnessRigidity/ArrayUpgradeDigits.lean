import Mettapedia.Combinatorics.WitnessRigidity.ArrayUpgradeLabels

/-!
# An arbitrary number of observable coordinates at a bounded price
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayUpgrade
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w : ℕ}


structure Distinguishes (S : Finset I) (f : I → K) (u : ℕ) (A : Finset (Finset I)) : Prop where
  small : ∀ T ∈ A, T.card ≤ u
  separates : ∀ i ∈ S, ∀ j, (j ∉ S ∨ f i ≠ f j) → ∃ T ∈ A, i ∈ T ∧ j ∉ T

theorem digits [Fintype J] [Nonempty J] [Fintype K]
    (S : Finset I) (f : I → J → K) (hu : 0 < u) :
    ∃ A, Distinguishes S f u A ∧ A.card*u ≤
      Fintype.card J*(S.card+Fintype.card K*(u-1)) := by
  choose B hB hc using fun j => labels S (fun i => f i j) hu
  refine ⟨univ.biUnion B,⟨?_,?_⟩,?_⟩
  · intro T ht
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp ht
    exact (hB j).small _ hj
  · intro i hi k hk
    by_contra! hh
    have hh' (j : J) : k ∈ S ∧ f i j = f k j := by
      obtain ⟨T,ht,h,hs⟩ := (hB j).hit _ hi
      exact hs k (hh T (mem_biUnion.mpr ⟨_,mem_univ _,ht⟩) h)
    exact hk.elim (fun h => h (hh' (Classical.arbitrary J)).1)
      (fun h => h (funext fun j => (hh' j).2))
  apply (Nat.mul_le_mul_right u (card_biUnion_le ..)).trans
  rw [sum_mul]
  exact (sum_le_sum fun j _ => hc j).trans_eq (by simp)

theorem code [Fintype K] (S : Finset I) (f : I → K) (hu : 0 < u)
    (hd : 0 < d) (ht : Fintype.card K ≤ t^d) :
    ∃ A, Distinguishes S f u A ∧ A.card*u ≤ d*(S.card+t*(u-1)) := by
  have : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card K ≤ Fintype.card (Fin d → Fin t) by
      rwa [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin])
  obtain ⟨A,h,hc⟩ := digits S (fun i => g (f i)) hu
  rw [Fintype.card_fin,Fintype.card_fin] at hc
  exact ⟨A,⟨h.small,fun i hi j hj => h.separates _ hi _
    (hj.imp id g.injective.ne)⟩,hc⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayUpgrade
