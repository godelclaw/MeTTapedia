import Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesGrid

/-!
# All cases of equality for short and weighted transversals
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

theorem saturated_iff (hp : 0 < a) :
    Saturated G H a b ↔ H = blocker G ∧ G.card ≤ b ∧
      (∀ E ∈ G, E.card = a) ∧ (G : Set (Finset I)).Pairwise Disjoint := by
  constructor
  · intro h
    have hc := matching_card h.disjoint (fun _ => h.uniform)
    obtain ⟨T,ht⟩ := card_pos.mp (hc.symm ▸ pow_pos hp G.card :
      0 < (blocker G).card)
    refine ⟨h.full,?_,fun _ => h.uniform,h.disjoint⟩
    rw [← matching_width h.disjoint ht]
    exact h.cap _ (h.full.symm ▸ ht)
  rintro ⟨rfl,hs,he,hd⟩
  refine ⟨hp,fun _ h => (he _ h).le,fun _ => mem_blocker.mp,
    fun _ h => (matching_width hd h).le.trans hs,?_⟩
  have hw : ∀ T ∈ blocker G, a^(b-T.card) = a^(b-G.card) :=
    fun _ h => by rw [matching_width hd h]
  rw [sum_congr rfl hw,sum_const,smul_eq_mul,matching_card hd he,
    ← pow_add,Nat.add_sub_of_le hs]

theorem maximal_iff (hp : 1 < a) (ha : ∀ E ∈ G, E.card ≤ a)
    (hm : ∀ T ∈ H, Minimal G T) (hb : ∀ T ∈ H, T.card ≤ b) :
    H.card = a^b ↔ H = blocker G ∧ G.card = b ∧
      (∀ E ∈ G, E.card = a) ∧ (G : Set (Finset I)).Pairwise Disjoint := by
  constructor
  · intro hc
    have hh : Saturated G H a b := by
      refine ⟨by omega,ha,hm,hb,le_antisymm (kraft ha hm hb) ?_⟩
      rw [← hc]
      simpa using sum_le_sum (s := H) (f := fun _ => 1) (g := fun T => a^(b-T.card))
        (fun _ _ => Nat.one_le_of_lt (pow_pos (show 0 < a by omega) _))
    have hu := matching_card hh.disjoint (fun _ => hh.uniform)
    rw [hh.full,hu] at hc
    exact ⟨hh.full,(pow_right_strictMono₀ hp).injective hc,fun _ => hh.uniform,hh.disjoint⟩
  rintro ⟨rfl,rfl,he,hd⟩
  exact matching_card hd he

end

end Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
