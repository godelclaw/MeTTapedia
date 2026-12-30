import Mettapedia.Combinatorics.WitnessRigidity.ArrayBandFull

/-!
# The cost of a band at arbitrary density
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


theorem Window.spend (h : Window V G d (b^2)) (hv : Recognizes V u)
    (hb : 2 ≤ b) (hu : b ≤ u) (hh : ∀ i ∈ G, 4*((b*b^2)^2)^2 ≤ (column V i).card) :
    ∃ R ⊆ G, ∃ A, Partial V (G \ R) u A ∧
      ∃ n ≤ G.card, n ≤ b^2*u ∧ b*R.card ≤ 2*n ∧
        A.card*u+n ≤ G.card+(price b u n+20*b)*u := by
  obtain ⟨z,hz⟩ := h.labels (by omega) hv
  obtain ⟨T,ht,hT,A,ha,hA⟩ := peel hz (by omega : 0 < u)
  obtain ⟨H,hs,hc,B,hb',hB⟩ :=
    band (h.mono ht) hv hb hu hT (fun i hi => hh _ (ht hi))
  refine ⟨T \ H,sdiff_subset.trans ht,A ∪ B,⟨?_,?_⟩,
    T.card,card_le_card ht,hT,hc,?_⟩
  · intro R hr
    exact (mem_union.mp hr).elim (ha.small _) (hb'.small _)
  · intro i hi j hd
    obtain ⟨hi,he⟩ := mem_sdiff.mp hi
    by_cases h : i ∈ T
    · have hp : i ∈ H := Classical.byContradiction fun hn => he (mem_sdiff.mpr ⟨h,hn⟩)
      obtain ⟨R,hr,hh⟩ := hb'.repairs _ hp _ hd
      exact ⟨R,mem_union_right _ hr,hh⟩
    obtain ⟨R,hr,hh⟩ := ha.repairs _ (mem_sdiff.mpr ⟨hi,h⟩) _ hd
    exact ⟨R,mem_union_left _ hr,hh⟩
  have he := Nat.mul_le_mul_right u (card_union_le A B)
  linarith [Nat.mul_le_mul_right u hB]

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayBand
