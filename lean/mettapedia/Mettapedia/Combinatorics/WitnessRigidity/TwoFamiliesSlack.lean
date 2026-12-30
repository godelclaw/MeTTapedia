import Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesLower

/-!
# A counting deficit controls missing swaps and short blockers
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

variable {c q l v : ℕ}

theorem pivot_back (hb : 0 < b) (D : ℕ) : pivot b (D+D/b) = D := by
  have hh := Nat.mod_add_div D b
  have hl := Nat.mod_lt D hb
  apply le_antisymm
  · apply Nat.le_of_lt_succ
    apply lt_of_not_ge
    intro h
    have := pivot_iff.mp h
    rw [Nat.succ_eq_add_one] at this
    have hu := Nat.div_mul_le_self D b
    nlinarith [Nat.zero_le (D % b)]
  rw [pivot_iff]
  nlinarith

theorem peak_back (hb : 0 < b) (D : ℕ) : peak b (D+D/b) = D.choose b * (D/b) := by
  rw [peak,pivot_back hb,gain,Nat.add_sub_cancel_left]

def faults (G : Finset (Finset I)) (C : Finset I → Finset I) (a : ℕ) (B : Finset I) :=
  defect G C B + (a-(C B).card)

theorem errors (h : Rows G C b (b+a)) (hb : 0 < b) (ha : 4*(b+1) ≤ b+a) :
    (∑ B ∈ G, faults G C a B) ≤
      (charge b+1)*((b+a)/b)*((b+a).choose b-G.card) := by
  let d := (b+a)/b
  have hr : Rows G C b (b+a+d) :=
    ⟨h.toPairs,h.size,fun B hB => (h.budget B hB).trans (Nat.le_add_right ..)⟩
  have ht : total G C b (b+a+d) = G.card*d + ∑ B ∈ G, (a-(C B).card) := by
    have hw : ∀ B ∈ G, paid b (b+a+d) (C B) = d+(a-(C B).card) := by
      intro B hB
      have := h.budget _ hB
      unfold paid
      rw [add_assoc,Nat.add_sub_add_left,add_comm a,Nat.add_sub_assoc (by omega)]
    rw [total,sum_congr rfl hw,sum_add_distrib,sum_const,smul_eq_mul]
  have he := hr.balance
  rw [ht,peak_back hb] at he
  have hl := hr.misses_le (ha.trans (Nat.le_add_right ..))
  let r := loss G C b (b+a+d)
  let z := ∑ B ∈ G, (a-(C B).card)
  let m := (b+a).choose b-G.card
  have hc : r+z = d*m := by
    unfold m
    rw [Nat.mul_sub,mul_comm d _,mul_comm d G.card]
    change r + (G.card*d + z) = (b+a).choose b*d at he
    omega
  simp only [faults,sum_add_distrib]
  change misses G C + z ≤ (charge b+1)*d*m
  rw [mul_assoc,← hc,add_mul,one_mul,mul_add]
  change misses G C ≤ charge b*r at hl
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
