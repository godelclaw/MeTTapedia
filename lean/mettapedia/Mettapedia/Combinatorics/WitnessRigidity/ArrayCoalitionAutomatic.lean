import Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalitionMargins

/-!
# A finite threshold for automatic coverage of all four patterns
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade ArrayBand

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}

variable [Fintype I]


theorem Budget.automatic (h : Budget V k d s) (hn : 2 ≤ Fintype.card I)
    (h₁ : 4+(k-2)*(2*d+s) < 2*Fintype.card I) (h₀ : 2*d+s < V.card) :
    ArrayCovers V 2 := by
  have hh : Patterns V := by
    refine ⟨h.cover,?_,?_⟩
    · intro i j hij
      have hd := h.directed hij
      have hp : (privateRows V i {j}).Nonempty := by
        apply card_pos.mp
        by_contra! h
        rw [show (privateRows V i {j}).card = 0 by omega,mul_zero] at hd
        omega
      obtain ⟨x,hx⟩ := hp
      obtain ⟨hi,hj⟩ := (private_mem (by simpa using hij : i ∉ ({j} : Finset I))).mp hx
      exact ⟨_,x.property,hi,disjoint_right.mp hj (mem_singleton_self _)⟩
    intro i j hij
    have hz := h.zeros hij
    obtain ⟨x,hx⟩ := card_pos.mp (by omega :
      0 < ((column V i ∪ column V j)ᶜ : Finset (↥V)).card)
    exact ⟨_,x.property,by simpa [column_mem] using hx⟩
  exact hh.covers hn

theorem automatic (hv : CoverTwo V) (hk : 2 ≤ k) (hw : ∀ T ∈ V, T.card ≤ k)
    (hn : 2 ≤ Fintype.card I)
    (h₁ : 4+(k-2)*(2*base (Fintype.card I) k+slack (Fintype.card I) V.card k) <
      2*Fintype.card I)
    (h₀ : 2*base (Fintype.card I) k+slack (Fintype.card I) V.card k < V.card) :
    ArrayCovers V 2 :=
  (budget hv hk hw).automatic hn h₁ h₀

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
