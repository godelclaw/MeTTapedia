import Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesMinimal

/-!
# A Kraft inequality for inclusion-minimal hitting sets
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

theorem kraft (ha : ∀ E ∈ G, E.card ≤ a) (hm : ∀ T ∈ H, Minimal G T)
    (hb : ∀ T ∈ H, T.card ≤ b) :
    (∑ T ∈ H, a^(b-T.card)) ≤ a^b := by
  induction b generalizing G H with
  | zero =>
    have hh : H ⊆ {∅} := fun T ht =>
      mem_singleton.mpr (card_eq_zero.mp (Nat.eq_zero_of_le_zero (hb T ht)))
    have := card_le_card hh
    simpa using this
  | succ b ih =>
    rcases G.eq_empty_or_nonempty with h|⟨E,he⟩
    · subst G
      have hh : H ⊆ {∅} := fun T ht => mem_singleton.mpr (hm T ht).empty
      simpa using (sum_le_sum_of_subset (f := fun T => a^(b+1-T.card)) hh)
    refine (on_edge hm he (fun T => a^(b+1-T.card))).trans ?_
    have hw (i) (_ : i ∈ E) :
        (∑ T ∈ H.filter (i ∈ ·), a^(b+1-T.card)) ≤ a^b := by
      rw [branch]
      refine ih (G := residual G i) (fun _ hz => ha _ (mem_filter.mp hz).1) ?_ ?_
      · intro X hx
        obtain ⟨T,ht,rfl⟩ := mem_image.mp hx
        obtain ⟨ht,hi⟩ := mem_filter.mp ht
        exact (hm _ ht).shrink hi
      intro X hx
      obtain ⟨T,ht,rfl⟩ := mem_image.mp hx
      obtain ⟨ht,hi⟩ := mem_filter.mp ht
      rw [card_erase_of_mem hi]
      have := hb _ ht
      omega
    apply (sum_le_sum hw).trans
    rw [sum_const,smul_eq_mul,pow_succ' a b]
    exact Nat.mul_le_mul_right _ (ha _ he)

theorem minimal_count (hp : 0 < a) (ha : ∀ E ∈ G, E.card ≤ a)
    (hm : ∀ T ∈ H, Minimal G T) (hb : ∀ T ∈ H, T.card ≤ b) :
    H.card ≤ a^b := by
  apply le_trans _ (kraft ha hm hb)
  simpa using sum_le_sum (s := H) (f := fun _ => 1) (g := fun T => a^(b-T.card))
    (fun _ _ => Nat.one_le_of_lt (pow_pos hp _))

end

end Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
