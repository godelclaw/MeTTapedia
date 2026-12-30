import Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesPrice

/-!
# Near the support maximum the promised DNF must be constant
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

theorem enough (ht : 2 ≤ t) (hd : 4*(t+1) ≤ D) :
    D-1 ≤ peak t D := by
  apply le_trans _ (gain_le t D (D-1))
  rw [gain,show D-(D-1) = 1 by omega,mul_one]
  exact binom_linear (by omega) (by omega)

theorem Irredundant.critical (h : Irredundant G b) (ha : ∀ A ∈ G, A.card ≤ a)
    (hb : 2 ≤ b) (hd : (r+1)*cutoff b ≤ b+a)
    (hh : peak b (b+a) + pivot b (b+a) ≤ (core G).card + r) :
    Critical G b a := by
  obtain ⟨m,hs⟩ := stable_exists hb hd
  have he := enough hb hs.le
  have hu : b+a ≤ (core G).card := by
    have := hs.spare
    have := hs.pivot_low
    have := Nat.le_mul_of_pos_left (1+b*cost b+r) hs.positive
    omega
  obtain ⟨H,C,hr,rfl⟩ := h.index ha hu
  exact (hr.transfer hb hd (hh.trans (Nat.add_le_add_right
    (card_le_card (second_sub ..)) _))).1

theorem nonconstant (ha : ∀ A ∈ G, A.card ≤ a)
    (hb : 2 ≤ b) (hd : (r+1)*cutoff b ≤ b+a)
    (hx : X.card ≤ b) (hn : ¬ DNF G X) :
    ∃ H ⊆ G, Agrees G H b ∧ (core H).card + r < peak b (b+a) + pivot b (b+a) := by
  obtain ⟨H,hs,he,hi⟩ := reduce G b
  refine ⟨H,hs,he,?_⟩
  by_contra! hh
  have hc := hi.critical (fun A h => ha A (hs h)) hb hd hh
  exact hn ((he _ hx).mpr (dnf_iff.mpr (hc.noSmall X hx)))

end

end Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
