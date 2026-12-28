import Mettapedia.Combinatorics.WitnessRigidity.PrivateDistance

/-!
# A packing bound for disjoint stars of the six-dimensional cube
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrivateFaces
open Finset CrossRead RereadGap
open scoped Classical

noncomputable section

variable {A C : Type*} [Fintype A] {T : Finset C} {f : C → Bits A}

theorem column_bound (T : Finset C) (b : C → Bool) :
    2 * (∑ i ∈ T, ∑ j ∈ T, if b i ≠ b j then 1 else 0) ≤ T.card * T.card := by
  let a := (T.filter fun i => b i = true).card
  let c := (T.filter fun i => b i ≠ true).card
  have hc : a + c = T.card := card_filter_add_card_filter_not (s := T) (fun i => b i = true)
  have he (i) : (∑ j ∈ T, if b i ≠ b j then 1 else 0) =
      (if b i = true then c else 0) + (if b i ≠ true then a else 0) := by
    cases b i
    · rw [ite_eq_right (by decide : false ≠ true),ite_eq_left (by decide : false ≠ true),zero_add]
      unfold a
      rw [card_eq_sum]
      exact sum_congr rfl fun j _ => by cases b j <;> rfl
    · rw [ite_eq_left (rfl : true = true),ite_eq_right (by decide : ¬ true ≠ true),add_zero]
      unfold c
      rw [card_eq_sum]
      exact sum_congr rfl fun j _ => by cases b j <;> rfl
  simp_rw [he]
  rw [sum_add_distrib,← sum_filter,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul]
  change 2 * (a*c+c*a) ≤ _
  rw [← hc]
  rcases le_total a c with h|h <;> nlinarith

theorem spread (T : Finset C) (f : C → Bits A) :
    2 * (∑ i ∈ T, ∑ j ∈ T, distance (f i) (f j)) ≤ Fintype.card A * (T.card*T.card) := by
  simp only [distance,card_eq_sum]
  have h := sum_le_sum (s := univ) (fun (k : A) _ => column_bound T (fun i => f i k))
  rw [← mul_sum,sum_const,card_univ,smul_eq_mul] at h
  simp_rw [sum_comm (s := T) (t := (univ : Finset A))]
  exact h

theorem plotkin_six (ha : Fintype.card A = 6)
    (hd : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → 4 ≤ distance (f i) (f j)) : T.card ≤ 4 := by
  have h (i) (hi : i ∈ T) : T.card*4 ≤ 4 + ∑ j ∈ T, distance (f i) (f j) := by
    have hh := sum_le_sum (s := T.erase i) (f := fun _ => 4)
      (g := fun j => distance (f i) (f j))
      (fun j hj => hd i hi j (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm)
    rw [sum_const,card_erase_of_mem hi,smul_eq_mul] at hh
    rw [← add_sum_erase T (fun j => distance (f i) (f j)) hi]
    omega
  have hu := sum_le_sum h
  rw [sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at hu
  have hv := spread T f
  rw [ha] at hv
  nlinarith

theorem star_packing (ha : Fintype.card A = 6)
    (hd : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (star (f i)) (star (f j))) :
    T.card ≤ 8 := by
  have h (s : Fin 2) : (T.filter (fun i => parity (f i) = s)).card ≤ 4 := by
    apply plotkin_six (f := f) ha
    intro i hi j hj hn
    obtain ⟨hi',he⟩ := mem_filter.mp hi
    obtain ⟨hj',he'⟩ := mem_filter.mp hj
    exact far (by omega) (he.trans he'.symm) (hd i hi' j hj' hn)
  have hh := sum_le_sum (s := univ) (fun s _ => h s)
  rw [← card_eq_sum_card_fiberwise (s := T) (t := univ) (f := fun i => parity (f i))
    (fun _ _ => mem_univ _),sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hh
  exact hh

end

end Mettapedia.Combinatorics.WitnessRigidity.PrivateFaces
