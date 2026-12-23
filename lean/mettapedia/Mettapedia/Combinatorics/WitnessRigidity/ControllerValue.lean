import Mettapedia.Combinatorics.WitnessRigidity.ControllerOptimal
import Mettapedia.Combinatorics.WitnessRigidity.ControllerRuler

/-!
# The mandatory action in a fastest blind countdown

The binary value of the remaining population decreases by at most one.
The only action achieving a unit decrease is the order of two in that
value. All other actions preserve every currently possible bit.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Contingent.Countdown
open Finset Controller.Clock
variable {m : ℕ} {s : Finset (Fin m)}

def value (s : Finset (Fin m)) := ∑ x ∈ s, 2 ^ x.val

theorem value_mono {t : Finset (Fin m)} (sub : s ⊆ t) : value s ≤ value t :=
  sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)

theorem value_pos (ne : s.Nonempty) : 0 < value s := by
  obtain ⟨x,hx⟩ := ne
  exact lt_of_lt_of_le (Nat.two_pow_pos x.val)
    (single_le_sum (f := fun i : Fin m => 2^i.val) (fun _ _ => Nat.zero_le _) hx)

@[simp] theorem value_zero : value s = 0 ↔ s = ∅ := by
  refine ⟨fun h => ?_,by rintro rfl; simp [value]⟩
  by_contra ne
  exact (value_pos (nonempty_iff_ne_empty.mpr ne)).ne' h

theorem value_below {k : ℕ} (le : k ≤ m) :
    value (univ.filter (fun x : Fin m => x.val < k)) + 1 = 2^k := by
  have eq : value (univ.filter (fun x : Fin m => x.val < k)) = ∑ i ∈ range k, 2^i := by
    apply sum_bij (fun i _ => i.val)
    · exact fun _ h => mem_range.mpr (mem_filter.mp h).2
    · exact fun _ _ _ _ e => Fin.ext e
    · intro i hi
      have lt := mem_range.mp hi
      exact ⟨⟨i,lt.trans_le le⟩,mem_filter.mpr ⟨mem_univ _,lt⟩,rfl⟩
    exact fun _ _ => rfl
  rw [eq]
  clear le eq
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ,pow_succ]; omega

theorem value_full (m : ℕ) : value (univ : Finset (Fin m)) + 1 = 2^m := by
  simpa using value_below (le_refl m)

theorem value_order (ne : s.Nonempty) : orderTwo (value s) = (s.min' ne).val := by
  let a := s.min' ne
  have h : a ∈ s := min'_mem _ _
  apply exact_order (value_pos ne)
  · apply dvd_sum
    intro x hx
    exact pow_dvd_pow _ (s.min'_le x hx)
  · intro div
    have high : 2^(a.val+1) ∣ value (s.erase a) := by
      apply dvd_sum
      intro x hx
      obtain ⟨diff,inside⟩ := mem_erase.mp hx
      have lt : a < x := lt_of_le_of_ne (s.min'_le _ inside) diff.symm
      exact pow_dvd_pow _ lt
    have eq : value (s.erase a) + 2^a.val = value s :=
      sum_erase_add _ (fun x : Fin m => 2^x.val) h
    have bad : 2^(a.val+1) ∣ 2^a.val := (Nat.dvd_add_iff_right high).mpr (by rwa [eq])
    exact (Nat.not_succ_le_self _) ((Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp bad)

theorem lower_only (ne : s.Nonempty) :
    advance univ s (s.min' ne) = s.erase (s.min' ne) ∪
      univ.filter (fun x : Fin m => x.val < (s.min' ne).val) := by
  ext y
  simp only [mem_advance,mem_univ,true_and,mem_union,mem_erase,mem_filter]
  constructor
  · rintro ⟨x,hx,⟨diff,rfl⟩ | ⟨lt,_⟩ | ⟨_,lt⟩⟩
    · exact .inl ⟨diff,hx⟩
    · exact ((s.min'_le x hx).not_gt lt).elim
    exact .inr lt
  · rintro (⟨diff,h⟩ | lt)
    · exact ⟨_,h,.inl ⟨diff,rfl⟩⟩
    exact ⟨_,s.min'_mem ne,.inr (.inr ⟨rfl,lt⟩)⟩

theorem value_drop (ne : s.Nonempty) : value (advance univ s (s.min' ne)) + 1 = value s := by
  rw [lower_only ne]
  have dis : Disjoint (s.erase (s.min' ne))
      (univ.filter (fun x : Fin m => x.val < (s.min' ne).val)) := by
    exact disjoint_left.mpr fun x hx hy =>
      (s.min'_le x (mem_erase.mp hx).2).not_gt (mem_filter.mp hy).2
  unfold value
  rw [sum_union dis,add_assoc]
  have eq := value_below (s.min' ne).isLt.le
  unfold value at eq
  rw [eq,sum_erase_add _ _ (s.min'_mem ne)]

theorem wrong_action (ne : s.Nonempty) {a : Fin m} (bad : a ≠ s.min' ne) :
    s ⊆ advance univ s a := by
  intro x hx
  refine mem_advance.mpr ⟨mem_univ _,?_⟩
  by_cases e : x = a
  · subst x
    exact ⟨_,s.min'_mem ne,.inr (.inl
      ⟨lt_of_le_of_ne (s.min'_le _ hx) (Ne.symm bad),rfl⟩)⟩
  exact ⟨x,hx,.inl ⟨e,rfl⟩⟩

end Mettapedia.Combinatorics.WitnessRigidity.Contingent.Countdown
