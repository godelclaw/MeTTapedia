import Mettapedia.Combinatorics.WitnessRigidity.RandomChoiceSurvival

/-!
# How many answer groups survive an initial restriction?
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.RandomChoice
open Finset
open scoped Classical
open HierarchicalChoice
variable {A B W : Type*}
variable [Fintype W] [DecidableEq W] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]


def remaining (s : Finset A) (z : Table A B W) : Finset B :=
  univ.filter fun j => Survives s (z j)

theorem tail (s : Finset A) (r : ℕ) :
    prob (fun z : Table A B W => r < (remaining s z).card) ≤
      (Fintype.card B * (1 - (3/4 : ℚ)^Fintype.card W)^s.card) / (r+1 : ℚ) := by
  let P (j : B) (z : Table A B W) := Survives s (z j)
  have he (j : B) : prob (P j) = (1 - (3/4 : ℚ)^Fintype.card W)^s.card :=
    (one (Survives s) j).trans (survival s)
  apply (le_div_iff₀ (by positivity : 0 < (r:ℚ)+1)).mpr
  apply le_trans (b := ∑ j : B, prob (P j))
  · unfold prob
    simp only [div_eq_mul_inv]
    rw [← sum_mul,sum_comm,mul_right_comm,Finset.sum_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro z _
    have hh : (∑ j, if P j z then (1:ℚ) else 0) = (remaining s z).card := by
      simp only [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      rfl
    rw [hh]
    by_cases h : r < (remaining s z).card
    · rw [ite_eq_left h,one_mul]
      exact_mod_cast h
    rw [ite_eq_right h,zero_mul]
    positivity
  simp [he]

omit [Fintype A] [Fintype W] [DecidableEq W] [DecidableEq B] in
theorem trim {s : Finset A} {z : Table A B W} (h : ¬ Common z) :
    ∃ t : Finset A, t.card ≤ s.card + (remaining s z).card ∧ ¬ SomeGroup t z := by
  unfold Common at h
  push Not at h
  choose i hi using h
  let u := remaining s z
  refine ⟨s ∪ u.image i,(card_union_le _ _).trans (Nat.add_le_add_left card_image_le _),?_⟩
  rintro ⟨j,hj⟩
  have hm : j ∈ u := mem_filter.mpr ⟨mem_univ _,fun x hx => hj x (mem_union_left _ hx)⟩
  exact hi j (hj _ (mem_union_right _ (mem_image_of_mem i hm)))

end Mettapedia.Combinatorics.WitnessRigidity.RandomChoice
