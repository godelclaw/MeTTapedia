import Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesCertificate

/-!
# Skew set pairs and priority selection after arbitrary deletions
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
open Finset Module
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}
variable {F : I → ℝ} {w : Fin (b+1) → J → ℝ} {f g : J → ℝ}
variable [LinearOrder J]

theorem chain (ha : ∀ i ∈ L, (P i).card ≤ a)
    (hc : Priority.Chain (available P) (tests I b) L) :
    L.card ≤ (a+b).choose a := by
  obtain ⟨w,hw⟩ := certificate ha b
  exact (hc.card (Subset.refl _) hw).trans (dimension w a)

/-- The entries need not have constant sizes. The two sides have separate caps. -/
theorem skew (ha : ∀ i ∈ L, (P i).card ≤ a) (hb : ∀ i ∈ L, (Q i).card ≤ b)
    (hd : ∀ i ∈ L, Disjoint (P i) (Q i))
    (hc : ∀ i ∈ L, ∀ j ∈ L, i < j → ¬ Disjoint (P i) (Q j)) :
    L.card ≤ (a+b).choose a := by
  apply chain (b := b) ha
  exact fun j hj => ⟨Q j,hb j hj,hd j hj,fun i hi hij => hc _ hi _ hj hij⟩

/-- Keep each priority result under fewer than k arbitrary deletions, simultaneously
for all continuations. With k = 1 this bounds the number of records ever needed. -/
theorem robust (ha : ∀ i ∈ L, (P i).card ≤ a) (b k : ℕ) :
    ∃ T ⊆ L, T.card ≤ k * (a+b).choose a ∧
      Priority.Preserves (available P) (tests I b) k L T := by
  obtain ⟨w,hw⟩ := certificate ha b
  exact ⟨_,Priority.core_subset,(hw.bound k).trans (Nat.mul_le_mul_left _ (dimension w a)),
    Priority.preserves_core⟩

theorem retained (ha : ∀ i ∈ L, (P i).card ≤ a) (b : ℕ) :
    (Priority.core (available P) (tests I b) 1 L).card ≤ (a+b).choose a := by
  obtain ⟨w,hw⟩ := certificate ha b
  simpa only [one_mul] using (hw.bound 1).trans (Nat.mul_le_mul_left _ (dimension w a))

end

end Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
