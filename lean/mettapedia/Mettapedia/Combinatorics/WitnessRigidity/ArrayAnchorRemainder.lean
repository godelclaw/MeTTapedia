import Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchorChoose

/-!
# Encoding unselected ranks in one reserved cell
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

variable {Q : ℕ → Finset (Mask r l × Fin t)}


def reserved (x : Mask r l) (t : ℕ) := ({x} : Finset (Mask r l)) ×ˢ (univ : Finset (Fin t))

theorem remainder (hg : Proper V G z) (hh : ∀ i ∈ G, z i < s^2)
    (hs : 0 < s) (hk : 0 < k) (hx : escape b D.card x)
    (ht : 2*(G.card+s*k) ≤ t*k) (w : ℕ) :
    ∃ B, Placed V G k (license D b w z) (reserved x t) B ∧ load B ≤ 2*G.card := by
  let e : Fin (s^2) ≃ Fin s × Fin s := Fintype.equivOfCardEq (by simp [pow_two])
  let f (i : I) := e ⟨z i % s^2,Nat.mod_lt _ (by positivity)⟩
  have hf : Proper V G f := by
    intro i hi j hj hd he
    have hc := congrArg Fin.val (e.injective he)
    simp only [Nat.mod_eq_of_lt (hh i hi),Nat.mod_eq_of_lt (hh j hj)] at hc
    exact hg _ hi _ hj hd hc
  obtain ⟨A,ha,hi,hw,hc⟩ := double f hk hf
  have ha' : A.card ≤ (reserved x t).card := by
    simp [reserved]
    apply le_of_mul_le_mul_right _ hk
    exact hc.trans ((Nat.mul_le_mul_left 2 (Nat.add_le_add_left
      (Nat.mul_le_mul_left s (Nat.sub_le ..)) _)).trans ht)
  have he (i) (_ : i ∈ G) (y) (hy : y ∈ reserved x t) : license D b w z i y := by
    have h : y.1 = x := mem_singleton.mp (mem_product.mp hy).1
    unfold license
    rw [h]
    exact .inr hx
  obtain ⟨B,hB,he⟩ := place ha hi ha' he
  exact ⟨_,hB,he.le.trans hw⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchor
