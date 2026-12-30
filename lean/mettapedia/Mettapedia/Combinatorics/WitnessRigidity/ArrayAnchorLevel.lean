import Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchorSelect

/-!
# A selected subfamily fitting its exact quota of positions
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


theorem single_level (G : Finset I) (hs : G.card+k ≤ w*k)
    (hk : 0 < k) (hw : 0 < w) (he : e < b) (h : ℕ)
    (hg : Proper V G z) (hl : ∀ i ∈ G, level b w (z i) = e) :
    ∃ H ⊆ G, points b h e * G.card ≤ b * H.card ∧
      ∃ A, Partial V H k A ∧ (∀ T ∈ A, T ⊆ H) ∧ work A ≤ H.card ∧
        A.card ≤ w*step b h e := by
  by_cases hz : 0 < points b h e
  · have hb : 0 < b := by omega
    have hh : 0 < 2*b*w := by positivity
    have he' : 0 < e := by unfold points at hz; omega
    let f : I → Fin (2*b*w) := fun i => ⟨z i % (2*b*w),Nat.mod_lt _ hh⟩
    have hd : Proper V G f := fun i hi j hj hh eq =>
      hg i hi j hj hh (label_eq he' (hl _ hi) (hl _ hj) (congrArg Fin.val eq))
    have ht : 2*w*points b h e ≤ Fintype.card (Fin (2*b*w)) := by
      rw [Fintype.card_fin,mul_right_comm]
      exact Nat.mul_le_mul_right w (Nat.mul_le_mul_left 2
        (show points b h e ≤ b by unfold points; omega))
    obtain ⟨H,hH,hm,A,ha,hi,hA,hc⟩ := popular_panel G f ht hk hd
    rw [Fintype.card_fin] at hm
    refine ⟨H,hH,?_,A,ha,hi,hA,?_⟩
    · apply le_of_mul_le_mul_left _ (show 0 < 2*w by positivity)
      linarith
    apply le_of_mul_le_mul_right _ hk
    rw [← step_room hz]
    linarith
  have hh : points b h e = 0 := by omega
  exact ⟨∅,empty_subset _,by simp [hh],∅,⟨by simp,by simp⟩,by simp,by simp [work],by simp⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchor
