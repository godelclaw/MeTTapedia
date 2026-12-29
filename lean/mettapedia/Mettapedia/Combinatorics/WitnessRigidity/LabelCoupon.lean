import Mettapedia.Combinatorics.WitnessRigidity.LabelUnion

/-!
# Two-sided estimates on the value from individual class sizes
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section

open Equiv

variable {Y L : Type*} [Fintype Y] {g : Y → L} {S T : Finset Y}

def omitted (g : Y → L) (S : Finset Y) (σ : Perm Y) (a : L) :=
  avoids (classOf g a) S σ

theorem omission (g : Y → L) (S : Finset Y) (σ : Perm Y) :
    (∃ a, omitted g S σ a) ↔ ¬ Onto (orbit g σ) S := by
  simp [omitted,avoids,Onto,orbit]

theorem omitted_negative (g : Y → L) (S : Finset Y) : NegativePairs (omitted g S) := by
  intro a b hab
  have he (σ : Perm Y) : (omitted g S σ a ∧ omitted g S σ b) ↔
      avoids (classOf g a ∪ classOf g b) S σ := by
    simp [omitted,avoids,forall_and]
  simp_rw [he]
  exact avoid_pair (classes_disjoint g hab) S

def misses (g : Y → L) (S : Finset Y) := Fintype.card (Perm Y) - counts g S

variable [Fintype L]

def omissions (g : Y → L) (S : Finset Y) := ∑ a, avoiding (classOf g a) S

theorem omissions_eq (g : Y → L) (S : Finset Y) :
    omissions g S = incidence (omitted g S) := by
  unfold incidence hitEvents
  rw [sum_comm]
  rfl

theorem miss_lower (g : Y → L) (S : Finset Y) :
    omissions g S * Fintype.card (Perm Y) ≤
      misses g S * (omissions g S + Fintype.card (Perm Y)) := by
  have hh := (omitted_negative g S).union_lower
  simp_rw [omission,missed_count,← omissions_eq] at hh
  exact hh

theorem miss_upper (g : Y → L) (S : Finset Y) : misses g S ≤ omissions g S := by
  rw [omissions_eq]
  unfold misses
  rw [← missed_count]
  exact sum_le_sum fun σ _ => (tick_mono (omission g S σ).mpr).trans tick_exists

theorem miss_half (h : Fintype.card (Perm Y) ≤ omissions g S) :
    Fintype.card (Perm Y) ≤ 2 * misses g S := by
  have hp := Fintype.card_pos (α := Perm Y)
  apply Nat.le_of_mul_le_mul_left _ (hp.trans_le h)
  apply (miss_lower _ _).trans
  exact (Nat.mul_le_mul_left _ (Nat.add_le_add_left h _)).trans_eq (by ring)

end

end Mettapedia.Combinatorics.WitnessRigidity.LabelCover
