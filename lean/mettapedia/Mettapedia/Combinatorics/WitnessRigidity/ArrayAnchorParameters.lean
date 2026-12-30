import Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchorAllowance

/-!
# Explicit simultaneous budgets for all populations below capacity
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchor
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade ArrayBand

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}


theorem scale_budget (hb : 6 ≤ b) (hp : b = 6*p) (hs : unitSize b ^ 2 ≤ s)
    (hu : b ≤ u) (hn : n ≤ b^2 * scaleW b s * u) :
    Budget b (b^3) (alphabet b) (copies b s) (scaleW b s) s (u/b) u n
      ((b+2)*b*scaleW b s*u) (b*scaleW b s*u) := by
  have hb' : 0 < b := by omega
  have hs' := lt_of_lt_of_le (pow_pos (unit_pos hb') 2) hs
  obtain ⟨hk,hm,ht⟩ := local_room hb hs' hu
  exact ⟨⟨p,hp⟩,hb',le_refl _,slots hb s,hs',hk,(scale_large hb hs').1,
    hm,ht,scale_error hb hs hn,balanced_room hb s u⟩

theorem cube_room (hs : unitSize b ^ 2 ≤ s) (hm : m ≤ (unitSize b*s)^2) :
    m ≤ s^3 :=
  hm.trans (by rw [mul_pow,pow_succ s 2,mul_comm (s^2)]; exact Nat.mul_le_mul_right _ hs)

theorem high [Fintype I] (hv : Recognizes V u) (hn : 0 < Fintype.card I)
    (hb : 6 ≤ b) (hp : b = 6*p) (hs : unitSize b ^ 2 ≤ s)
    (hu : b ≤ u) (hm : V.card ≤ (unitSize b*s)^2)
    (hl : unitSize b*s*u ≤ 2*Fintype.card I) :
    ∃ H, (univ \ H).card ≤ 4*b*scaleW b s*u ∧
      ∃ A, Partial V H u A ∧ A.card ≤ (b+14)*b*scaleW b s := by
  have hb' : 0 < b := by omega
  have hs' := lt_of_lt_of_le (pow_pos (unit_pos hb') 2) hs
  have hn' := hv.bound hm
  rw [scale_eq] at hn'
  have hg := scale_budget hb hp hs hu hn'
  have he : b*s ≤ unitSize b*s := by
    rw [scale_eq]
    exact Nat.mul_le_mul (by nlinarith) (scale_large hb hs').2.2
  obtain ⟨H,hh,A,ha,hA⟩ := anchored hv hn (by omega) hm hl (cube_room hs hm)
    (scale_eq b s) he hg (by rw [scale_eq]; exact le_of_eq (by ring))
  rw [copies_count] at hA
  refine ⟨H,?_,A,ha,hA⟩
  apply le_of_mul_le_mul_left _ hb'
  rw [scale_eq] at hh
  linarith

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchor
