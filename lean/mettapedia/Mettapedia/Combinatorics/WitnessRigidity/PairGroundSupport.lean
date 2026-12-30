import Mettapedia.Combinatorics.WitnessRigidity.PairGroundLayers

/-!
# Few ground sites on the smaller side when integer loss is small
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PairGround
open Finset PersistentProbe
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}

theorem Rows.iterate (h : Rows G C t D) (hs : core (bad G C b) ⊆ S)
    (hk : 1 ≤ k) (hl : k ≤ t) :
    (core G \ S).card * b^k ≤ (layer G S k).card * k.factorial * b := by
  induction k, hk using Nat.le_induction with
  | base => simpa using Nat.mul_le_mul_right b (base_layer G S)
  | succ k hk ih =>
    rw [pow_succ,← mul_assoc]
    refine (Nat.mul_le_mul_right _ (ih (by omega))).trans ?_
    have hr := Nat.mul_le_mul_right (k.factorial*b) (h.grow hs hl)
    rw [Nat.factorial_succ]
    linarith

theorem Rows.surplus (h : Rows G C t D) (ht : 1 ≤ t)
    (hb : 0 < b) (hu : D ≤ n*b) (hs : core (bad G C b) ⊆ S) :
    (core G \ S).card ≤ n^t * t.factorial * b := by
  have hh := (card_le_card (h.top S)).trans (h.count.trans
    ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hu t)))
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hb t)
  refine (h.iterate hs ht le_rfl).trans ?_
  rw [mul_pow] at hh
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hh)).trans ?_
  exact le_of_eq (by ring)

theorem Rows.core_le (h : Rows G C t D) : (core G).card ≤ t * G.card := by
  apply card_biUnion_le.trans
  simp only [id_eq]
  rw [sum_congr rfl fun _ ha => h.size _ ha]
  simp [mul_comm]

theorem Rows.support (h : Rows G C t D) (ht : 1 ≤ t)
    (hb : 0 < b) (hu : D ≤ n*b) :
    (core G).card ≤ n^t * t.factorial * b + t*(bad G C b).card := by
  have hs : bad G C b ⊆ G := union_subset (filter_subset _ _) (filter_subset _ _)
  exact (card_le_card_sdiff_add_card (s := core G) (t := core (bad G C b))).trans
    (Nat.add_le_add (h.surplus ht hb hu (Subset.refl _)) (h.restrict hs).core_le)

theorem absorb (h₁ : m ≤ n*b+t*r) (h₂ : r*b ≤ a*m)
    (hb : 2*a*t ≤ b) (hp : 0 < b) :
    m ≤ 2*n*b ∧ r ≤ 2*a*n := by
  have hl := Nat.mul_le_mul_left b h₁
  have hr := Nat.mul_le_mul_left (2*t) h₂
  have hh := Nat.mul_le_mul_right m hb
  have hm : m ≤ 2*n*b := Nat.le_of_mul_le_mul_left (by nlinarith) hp
  exact ⟨hm,Nat.le_of_mul_le_mul_right (by nlinarith [Nat.mul_le_mul_left a hm]) hp⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.PairGround
