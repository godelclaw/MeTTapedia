import Mettapedia.Combinatorics.WitnessRigidity.LabelSavings

/-!
# Randomly permuting a square array with one unused label
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section

open Equiv

variable {T : Type*} [Fintype T]

theorem off_sum {f : T → ℕ} (a : T) {c : ℕ} (h : ∀ b, b ≠ a → f b = c) :
    (∑ i, f i) = (Fintype.card T - 1)*c + f a := by
  rw [← sum_erase_add _ _ (mem_univ a)]
  have he : (∑ i ∈ univ.erase a, f i) = ∑ _ ∈ univ.erase a, c :=
    sum_congr rfl fun i hi => h i (mem_erase.mp hi).1
  rw [he,sum_const,card_erase_of_mem (mem_univ a),card_univ,smul_eq_mul]

abbrev Shuffle (T : Type*) := Perm (T × T) × Perm (Option T)
def bucket (w : Shuffle T) (y : T × T) := w.2 (some (w.1 y).1)

theorem bucket_size (w : Shuffle T) (y : T × T) :
    (∑ z, tick (bucket w z = bucket w y)) = Fintype.card T := by
  calc
    _ = ∑ z : T × T, tick (z.1 = (w.1 y).1) := by
      exact Fintype.sum_equiv w.1 _ _ fun z => by simp [bucket]
    _ = Fintype.card T := by
      rw [Fintype.sum_prod_type]
      simp only [sum_const,card_univ,smul_eq_mul,← mul_sum]
      simp [tick]

theorem bucket_swap (y z b : T × T) (hz : z ≠ y) (hb : b ≠ y) :
    (∑ w : Shuffle T, tick (bucket w b = bucket w y)) =
      ∑ w : Shuffle T, tick (bucket w z = bucket w y) := by
  let e : Perm (Shuffle T) :=
    (Equiv.mulRight (swap z b)).prodCongr (Equiv.refl _)
  apply Fintype.sum_equiv e
  intro w
  have he (u : T × T) : bucket (e w) u = bucket w (swap z b u) := rfl
  rw [he,he,swap_apply_left,swap_apply_of_ne_of_ne hz.symm hb.symm]

theorem bucket_collision (ht : 2 ≤ Fintype.card T) {y z : T × T} (hz : z ≠ y) :
    (Fintype.card T + 1) * (∑ w : Shuffle T, tick (bucket w z = bucket w y)) =
      Fintype.card (Shuffle T) := by
  let H := fun b => ∑ w : Shuffle T, tick (bucket w b = bucket w y)
  have he : (∑ b, H b) = Fintype.card (Shuffle T) * Fintype.card T := by
    unfold H
    rw [sum_comm]
    simp [bucket_size]
  rw [off_sum (f := H) y (c := H z) (fun b => bucket_swap y z b hz),
    Fintype.card_prod,show H y = Fintype.card (Shuffle T) by simp [H]] at he
  have ha : Fintype.card T * Fintype.card T - 1 =
      (Fintype.card T - 1) * (Fintype.card T + 1) := by
    obtain ⟨i,h⟩ := Nat.exists_eq_add_of_le ht
    rw [h]
    exact Nat.sub_eq_of_eq_add (by rw [show 2+i-1 = i+1 by omega]; ring)
  rw [ha,mul_assoc] at he
  apply Nat.eq_of_mul_eq_mul_left (show 0 < Fintype.card T - 1 by omega)
  change _ * (_ * H z) = _
  rw [← Nat.add_right_cancel_iff (n := Fintype.card (Shuffle T))]
  rw [he,Nat.sub_mul,one_mul,Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (by omega))]
  exact mul_comm _ _

end

end Mettapedia.Combinatorics.WitnessRigidity.LabelCover
