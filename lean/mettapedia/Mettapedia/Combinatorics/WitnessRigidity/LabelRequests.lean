import Mettapedia.Combinatorics.WitnessRigidity.LabelDeletion

/-!
# One map covers all requested labels after many different deletions
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section

variable {Ω Y L J : Type*}

theorem tick_sum {S : Finset Y} {p : Y → Prop} [DecidablePred p] :
    (∑ y ∈ S, tick (p y)) = (S.filter p).card := by
  have e (y : Y) : tick (p y) = if p y then 1 else 0 := by
    by_cases h : p y <;> simp [h]
  simp_rw [e]
  rw [← sum_filter]
  simp

theorem tick_exists {p : J → Prop} [Fintype J] :
    tick (∃ j, p j) ≤ ∑ j, tick (p j) := by
  by_cases hp : ∃ j, p j
  · rw [tick_true hp]
    obtain ⟨j,hj⟩ := hp
    apply le_trans _ (single_le_sum (f := fun j => tick (p j))
      (fun _ _ => Nat.zero_le _) (mem_univ j))
    simp [hj]
  · rw [tick_false hp]; exact Nat.zero_le _

/-- A request is active only if its set contains the deleted point. -/
def Covers (f : Y → L) (S : J → Finset Y) (a : J → L) (d : Y) :=
  ∀ j, d ∈ S j → ∃ y ∈ S j, y ≠ d ∧ f y = a j

variable [Fintype Ω] {g : Ω → Y → L} {t : ℕ}

omit [Fintype Ω] in
theorem fails_iff {w : Ω} {S : J → Finset Y} {a : J → L} {d : Y} :
    ¬ Covers (g w) S a d ↔ ∃ j, d ∈ S j ∧ hits g ((S j).erase d) (a j) w = 0 := by
  simp only [Covers,not_forall,no_hits,mem_erase]
  grind

theorem single_loss (h : Regular g t) (ht : 0 < t) (U S : Finset Y) (a : L) :
    (∑ d ∈ U, ∑ w, tick (d ∈ S ∧ hits g (S.erase d) a w = 0)) ≤ t * Fintype.card Ω := by
  have he (d : Y) : (∑ w, tick (d ∈ S ∧ hits g (S.erase d) a w = 0)) =
      if d ∈ S then ∑ w, tick (hits g (S.erase d) a w = 0) else 0 := by
    by_cases hd : d ∈ S <;> simp [hd]
  simp_rw [he]
  rw [← sum_filter]
  exact (sum_le_sum_of_subset_of_nonneg (fun _ hd => (mem_filter.mp hd).2)
    (fun _ _ _ => Nat.zero_le _)).trans (deletion_bound h ht S a)

variable [Fintype J]

theorem total_loss (h : Regular g t) (ht : 0 < t) (U : Finset Y)
    (S : J → Finset Y) (a : J → L) :
    (∑ w, ∑ d ∈ U, tick (¬ Covers (g w) S a d)) ≤
      Fintype.card Ω * (Fintype.card J * t) := by
  rw [sum_comm]
  simp_rw [fails_iff]
  apply le_trans (sum_le_sum (fun d hd => sum_le_sum (fun w hw => tick_exists)))
  simp_rw [show ∀ d : Y, (∑ w, ∑ j, tick (d ∈ S j ∧ hits g ((S j).erase d) (a j) w = 0)) =
      ∑ j, ∑ w, tick (d ∈ S j ∧ hits g ((S j).erase d) (a j) w = 0) from fun _ => sum_comm]
  rw [sum_comm]
  apply le_trans (sum_le_sum (s := univ) (fun j _ => single_loss h ht U (S j) (a j)))
  simp [mul_comm,mul_left_comm]

variable [Nonempty Ω]

theorem many (h : Regular g t) (ht : 0 < t) (U : Finset Y)
    (S : J → Finset Y) (a : J → L) :
    ∃ w, U.card ≤ (U.filter (Covers (g w) S a)).card + Fintype.card J * t := by
  obtain ⟨w,hw⟩ : ∃ w, (∑ d ∈ U, tick (¬ Covers (g w) S a d)) ≤ Fintype.card J * t := by
    by_contra! hbad
    have hh := sum_lt_sum_of_nonempty univ_nonempty (fun w _ => hbad w)
    have hl := total_loss h ht U S a
    simp only [sum_const,card_univ,smul_eq_mul] at hh
    exact (not_lt_of_ge hl) hh
  rw [tick_sum] at hw
  refine ⟨w,?_⟩
  have := card_filter_add_card_filter_not (s := U) (Covers (g w) S a)
  omega

theorem exists_cover (h : Regular g t) (ht : 0 < t) (U : Finset Y)
    (S : J → Finset Y) (a : J → L) (hu : Fintype.card J * t < U.card) :
    ∃ w d, d ∈ U ∧ Covers (g w) S a d := by
  obtain ⟨w,hw⟩ := many h ht U S a
  obtain ⟨d,hd⟩ := card_pos.mp
    (show 0 < (U.filter (Covers (g w) S a)).card by omega)
  exact ⟨w,d,mem_filter.mp hd⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.LabelCover
