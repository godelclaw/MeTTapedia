import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderPenalty
import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderFrame

/-!
# Round trips, individual comparisons and crossings
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

open Filter Topology SpokeFit PatternRate

variable {X Y K : Type*} {R : X → X → Prop} {c : X → X → ℝ} {a b n m : ℕ}


variable {H I : Type*}

namespace Frame

variable [Fintype X] (F : Frame X H) {A d : ℝ}

theorem round_trip {x y : X} (h : F.group x = F.group y) (A d : ℝ) :
    F.price A d x y + F.price A d y x = 2*F.base d x y := by
  rw [price,price,ite_eq_left h,ite_eq_left h.symm,F.flip x y,Int.cast_neg,F.base_sym d y x]
  ring

theorem penalty {t : ℕ} (ht : 0 < t) (ha : A = 2*(t:ℝ)^3) :
    Penalty (F.price A A) F.good t := by
  have hp : 2 ≤ A := by
    exact ha ▸ (show (2 : ℝ) ≤ 2*(t:ℝ)^3 by
      exact le_mul_of_one_le_right (by norm_num)
        (one_le_pow₀ (by exact_mod_cast (show 1 ≤ t from ht))))
  intro x y
  by_cases hg : F.group x = F.group y
  · rw [F.round_trip hg]
    by_cases he : x = y
    · subst y
      simp [base,F.refl]
    unfold base
    rw [ite_eq_right he]
    split_ifs <;> linarith
  rw [price,price,ite_eq_right hg,ite_eq_right (Ne.symm hg)]
  have := F.outside_ge hp
  split_ifs <;> linarith

theorem single (ha : 2 ≤ A) (x y : X) :
    SameSign (F.price A 1 x y) (F.price A A x y) := by
  rcases eq_or_ne x y with h|h
  · rw [h,F.norm _ _ _,F.norm _ _ _]
    exact .inr (.inl ⟨rfl,rfl⟩)
  by_cases hg : F.group x = F.group y
  · rw [price,price,ite_eq_left hg,ite_eq_left hg]
    have hn : F.skew x y ≠ 0 := by
      intro he
      have hh := F.unit x y hg h
      rw [he,abs_zero] at hh
      exact (by positivity : (0 : ℤ) < 2 ^ F.index x y).ne hh
    have hu : (1:ℝ) ≤ Fintype.card X := by
      exact_mod_cast Fintype.card_pos_iff.mpr (show Nonempty X from ⟨x⟩)
    have hl := le_mul_of_one_le_left (show 0 ≤ A by linarith) hu
    exact signed_cost (by positivity) (by linarith)
      ((F.base_abs ha (by norm_num) (by linarith) x y).trans hl)
      ((F.base_abs ha (by linarith) le_rfl x y).trans hl) hn
  rw [price,price,ite_eq_right hg,ite_eq_right hg]
  have hh : -F.outside A < 0 := by linarith [F.outside_ge ha]
  exact .inl ⟨hh,hh⟩

theorem crossing (ha : 2 ≤ A) (hd : 0 < d) (C : Cycle R) (z : ↥C.nodes)
    (hz : F.group z ≠ F.group (C.step z)) : C.weight (F.price A d) < 0 := by
  rw [Cycle.weight,← add_sum_erase _ _ (mem_univ z),price,ite_eq_right hz]
  have he : ∑ i ∈ univ.erase z, F.price A d i (C.step i) ≤ Fintype.card X * F.ceiling A := by
    apply (sum_le_sum (fun (i : ↥C.nodes) _ => F.upper ha hd i (C.step i))).trans
    rw [sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (F.ceiling_pos ha).le
    exact_mod_cast ((card_le_univ (univ.erase z)).trans (by
      rw [Fintype.card_coe]
      exact card_le_univ _))
  rw [outside]
  linarith

end Frame
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
