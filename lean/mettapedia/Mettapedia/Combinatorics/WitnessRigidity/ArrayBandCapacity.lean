import Mettapedia.Combinatorics.WitnessRigidity.ArrayBandMixed

/-!
# Local room and a global incidence budget suffice
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayBand
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}

variable {G H : Finset I} {Z : I → Finset J} {X Y : Finset J}

variable {f : I → ℕ} {P : Finset ℕ}

variable {D : Finset (Fin b × Fin b)} {z : I → Fin b × Fin b}


theorem regroup (hp : ∀ i ∈ H, f i ∈ P) :
    ∑ x ∈ P, (group H f x).card = H.card :=
  (card_eq_sum_card_fiberwise hp).symm

theorem regroup_chosen (hp : ∀ i ∈ H, f i ∈ P) :
    ∑ x ∈ P, (chosen (group H f x) z D).card = (chosen H z D).card := by
  have hh (x : ℕ) : chosen (group H f x) z D = group (chosen H z D) f x := by
    ext i
    simp [chosen,group,and_assoc,and_comm]
  simp_rw [hh]
  exact regroup fun i hi => hp _ (mem_filter.mp hi).1

theorem capacity (hi : Internal H V f) (hd : Proper V H z) (hk : 0 < k)
    (ht : ∀ x, 2*(group H f x).card+(D.card+1+2*b)*k ≤ r*k)
    (hg : 2*H.card+r*k ≤ r*u+(chosen H z D).card) :
    ∃ A, Partial V H u A ∧ A.card ≤ r := by
  let P := H.image f
  have hp : ∀ i ∈ H, f i ∈ P := fun i hh => mem_image_of_mem f hh
  choose F hF hs using fun x => mixed
    (hd.restrict (show group H f x ⊆ H from filter_subset ..)) hk (ht x)
  refine glue hi hp (fun x _ => hF x) ?_
  have hh := sum_le_sum (s := P) (fun x _ => hs x)
  rw [sum_add_distrib,regroup_chosen hp,← mul_sum,regroup hp] at hh
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayBand
